module
public import ThetaCurve
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting

/-! Counting zeros of theta sections on a cut Abel curve.
The two lifts of a side differ by a lattice period. Their logarithmic
increments therefore differ by an explicit linear term. We sum these
terms over a canonical boundary word and evaluate the same increment
from inside a disk representing the cut surface. -/
@[expose] public section
open Matrix Complex Set Filter Topology Metric
open scoped ENat
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ} {Y : Type} {T : Period g}

/-- One positive turn in the logarithm plane. -/
def turn : ℂ := 2 * Real.pi * I

theorem turn_ne_zero : turn ≠ 0 := mul_ne_zero
  (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- Both sides are parametrized in the same direction. If the second
lift differs by m+Tn, the second increment minus the first is
-2πi nᵀ (v(q)-v(p)), independently of the logarithm branches. -/
theorem paired_log_change {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (hs : Tᵀ = T) (a b m n : IntVec g)
    {v : X → Vec g} {L R : X → ℂ} (hv : Continuous v)
    (hL : Continuous L) (hR : Continuous R)
    (eL : ∀ x, exp (L x) = character T a b (v x))
    (eR : ∀ x, exp (R x) = character T a b (shift T (v x) m n)) (p q : X) :
    (R q - R p) - (L q - L p) = -turn * (embed n ⬝ᵥ (v q - v p)) := by
  let D := fun x => R x -
      (Real.pi * I * (common T (v x) n + ((a ⬝ᵥ m - n ⬝ᵥ b : ℤ) : ℂ)) + L x)
  have hc : Continuous D := by
    unfold D common dotProduct
    fun_prop
  have he (x : X) : exp (D x) = 1 := by
    unfold D
    rw [exp_sub, exp_add, eR, eL, translate T hs]
    exact div_self (by rw [← translate T hs, ← eR]; exact exp_ne_zero _)
  have hd : D q = D p :=
    isCoveringMap_exp.const_of_comp hc
      (fun x y => Subtype.ext ((he x).trans (he y).symm)) q p
  unfold D common at hd
  rw [dotProduct_sub]
  unfold turn
  linear_combination hd

def axis (i : Fin g) : IntVec g := Pi.single i 1

/-- A boundary, measured in turns from 0 to 1, with the canonical
word Aᵢ Bᵢ Aᵢ⁻¹ Bᵢ⁻¹. Both members of a pair are parametrized in
the positive direction of the corresponding cycle. Thus A' and B
run backwards along the boundary. No linear parametrization is required. -/
structure PairedSides (T : Period g) (V : ℝ → Vec g) where
  q : ℕ → ℝ
  r : Fin g → ℝ
  s : Fin g → ℝ
  t : Fin g → ℝ
  start : q 0 = 0
  finish : q g = 1
  A : ∀ i : Fin g, Path (q i.val) (r i)
  A' : ∀ i : Fin g, Path (t i) (s i)
  B : ∀ i : Fin g, Path (q (i.val+1)) (t i)
  B' : ∀ i : Fin g, Path (r i) (s i)
  shiftA : ∀ i u, V (A' i u) = shift T (V (A i u)) 0 (axis i)
  shiftB : ∀ i u, V (B' i u) = shift T (V (B i u)) (axis i) 0
  periodA : ∀ i, V (r i) - V (q i.val) = embed (axis i)

theorem PairedSides.increment {V : ℝ → Vec g} (S : PairedSides T V)
    (hs : Tᵀ = T) (a b : IntVec g)
    {L : ℝ → ℂ} (hv : Continuous V) (hl : Continuous L)
    (he : ∀ x, exp (L x) = character T a b (V x)) :
    L 1 - L 0 = turn * g := by
  have pair (i : Fin g) : L (S.q (i.val+1)) - L (S.q i.val) = turn := by
    have eA := paired_log_change hs a b 0 (axis i)
      (hv.comp (S.A i).continuous) (hl.comp (S.A i).continuous)
      (hl.comp (S.A' i).continuous) (fun u => he _) (fun u => by
        simp only [Function.comp_apply, he, S.shiftA]) 0 1
    have eB := paired_log_change hs a b (axis i) 0
      (hv.comp (S.B i).continuous) (hl.comp (S.B i).continuous)
      (hl.comp (S.B' i).continuous) (fun u => he _) (fun u => by
        simp only [Function.comp_apply, he, S.shiftB]) 0 1
    simp only [Function.comp_apply,Path.source,Path.target,S.periodA,embed_dot,axis,
      single_dotProduct,Pi.single_eq_same,Int.cast_one,mul_one] at eA
    have ez : embed (0 : IntVec g) = 0 := by ext; simp [embed]
    simp only [Function.comp_apply,Path.source,Path.target,ez,zero_dotProduct,mul_zero] at eB
    linear_combination -eA + eB
  have h := Finset.sum_range_sub (fun k => L (S.q k)) g
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [pair,S.start,S.finish,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h.symm,mul_comm]

/-- Application of the argument principle when the zero list and the
boundary logarithm have already been obtained. Each z in Z is a zero
of order d z on the cut surface and projects to p z on the curve. -/
theorem degree_of_argument_principle {α : Type*} {V : ℝ → Vec g}
    (S : PairedSides T V) (hs : Tᵀ = T) (a b : IntVec g)
    {L : ℝ → ℂ} (hv : Continuous V) (hl : Continuous L)
    (he : ∀ x, exp (L x) = character T a b (V x))
    (ord : Y → ℕ∞) (Z : Finset α) (d : α → ℕ) (p : α → Y)
    (count : L 1 - L 0 = turn * (∑ z ∈ Z, d z : ℕ))
    (cover : ∀ y, ord y ≠ 0 → ∃ z ∈ Z, p z = y)
    (order : ∀ z ∈ Z, ord (p z) = d z) : DegreeBound ord g := by
  classical
  have h : (∑ z ∈ Z, d z) = g := by
    exact_mod_cast mul_left_cancel₀ turn_ne_zero (count.symm.trans (S.increment hs a b hv hl he))
  intro s
  rw [← Finset.sum_filter_ne_zero]
  have sub : s.filter (fun y => ord y ≠ 0) ⊆ Z.image p :=
    fun y hy => Finset.mem_image.mpr (cover y (Finset.mem_filter.mp hy).2)
  calc
    _ ≤ ∑ y ∈ Z.image p, ord y :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => bot_le)
    _ ≤ ∑ z ∈ Z, ord (p z) := Finset.sum_image_le_of_nonneg (fun _ _ => bot_le)
    _ = ∑ z ∈ Z, (d z : ℕ∞) := Finset.sum_congr rfl order
    _ = _ := by rw [←Nat.cast_sum,h]

namespace Disk

abbrev D := closedBall (0 : ℂ) 1
abbrev U := ball (0 : ℂ) 1

/-- A positively oriented traversal of the unit circle. -/
def rim (x : ℝ) : ℂ := exp (turn * x)

theorem rim_continuous : Continuous rim := by unfold rim; fun_prop

@[simp] theorem rim_norm (x : ℝ) : ‖rim x‖ = 1 := by
  simp [rim,turn,norm_exp]

theorem rim_mem (x : ℝ) : rim x ∈ D := by simp [D]

variable {F : ℂ → ℂ}

/-- All zeros are interior, isolated and of finite order. Compactness
of the closed disk then gives a finite set with no prescribed size. -/
theorem finite_zeros (hc : ContinuousOn F D) (ha : AnalyticOnNhd ℂ F U)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → F z ≠ 0) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ D ∧ F z = 0) ∧
      ∀ z ∈ Z, z ∈ U ∧ analyticOrderAt F z ≠ ⊤ := by
  have int (z) (hz : z ∈ D ∧ F z = 0) : z ∈ U := by
    have le : ‖z‖ ≤ 1 := by simpa [D] using hz.1
    have lt := lt_of_le_of_ne le (fun h => hn z h hz.2)
    simpa [U] using lt
  have iso (z) (hz : z ∈ U) : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0 := by
    by_contra h
    have hf : ∃ᶠ w in 𝓝[≠] z, F w = 0 := h
    have eq := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0:ℂ) 1).isPreconnected hz hf
    have eqD := eq.of_subset_closure hc continuousOn_const ball_subset_closedBall
      (by rw [U, closure_ball _ one_ne_zero])
    exact hn 1 norm_one (eqD (by simp [D] : (1:ℂ) ∈ D))
  let Z := D ∩ F ⁻¹' ({0} : Set ℂ)
  have hcZ : IsCompact Z := (isCompact_closedBall _ _).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hdZ : IsDiscrete Z := by
    apply IsDiscrete.of_nhdsWithin
    intro z hz
    rw [le_pure_iff]
    change ∀ᶠ w in 𝓝[Z] z, w = z
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp (iso z (int z hz))] with w hw hwZ
    exact by_contradiction fun h => hw h hwZ.2
  have fin := hcZ.finite hdZ
  refine ⟨fin.toFinset,fun z => fin.mem_toFinset,?_⟩
  intro z hz
  have hi := int z (fin.mem_toFinset.mp hz)
  refine ⟨hi,fun h => ?_⟩
  have ev := (analyticOrderAt_eq_top.mp h).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  exact (iso z hi).frequently (by simpa using ev)

private def factors (Z : Finset ℂ) (d : ℂ → ℕ) (w : ℂ) : ℂ :=
  ∏ z ∈ Z, (w-z)^d z

private theorem factors_continuous (Z : Finset ℂ) (d : ℂ → ℕ) :
    Continuous (factors Z d) := by
  unfold factors
  exact continuous_finsetProd _ (fun _ _ => by fun_prop)

private theorem factors_ne {Z : Finset ℂ} (d : ℂ → ℕ) {z : ℂ} (hz : z ∉ Z) :
    factors Z d z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hw => pow_ne_zero _
    (sub_ne_zero.mpr (fun e => hz (e.symm ▸ hw)))

/-- Divide by the monic product of all linear zero factors, with
multiplicity. At each zero the value is chosen by local cancellation. -/
private theorem divide_zeros (hc : ContinuousOn F D) (ha : AnalyticOnNhd ℂ F U)
    (Z : Finset ℂ) (d : ℂ → ℕ) (hZ : ∀ z, z ∈ Z ↔ z ∈ D ∧ F z = 0)
    (ho : ∀ z ∈ Z, z ∈ U ∧ analyticOrderAt F z = d z) :
    ∃ G : ℂ → ℂ, ContinuousOn G D ∧ ∀ z ∈ D, G z ≠ 0 ∧ F z = factors Z d z * G z := by
  classical
  have localQ (z : ℂ) (hz : z ∈ D) : ∃ f : ℂ → ℂ, ContinuousWithinAt f D z ∧
      f z ≠ 0 ∧ ∀ᶠ w in 𝓝[D] z, F w = factors Z d w * f w := by
    by_cases h : z ∈ Z
    · obtain ⟨hi,he⟩ := ho z h
      obtain ⟨u,hu,hu0,hfu⟩ := (ha z hi).analyticOrderAt_eq_natCast.mp he
      let Q := factors (Z.erase z) d
      have hQ : Continuous Q := factors_continuous _ _
      have hQ0 : Q z ≠ 0 := factors_ne d (Finset.notMem_erase _ _)
      refine ⟨u/Q, hu.continuousAt.continuousWithinAt.div
        hQ.continuousWithinAt hQ0, div_ne_zero hu0 hQ0,?_⟩
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hfu,hQ.continuousAt.eventually_ne hQ0] with w hw hn
      have e : factors Z d w = (w-z)^d z * Q w :=
        (Finset.mul_prod_erase Z (fun x => (w-x)^d x) h).symm
      rw [hw,e,smul_eq_mul,Pi.div_apply,mul_assoc,mul_div_cancel₀ _ hn]
    · have hP := factors_continuous Z d
      have hP0 := factors_ne d h
      have hF0 : F z ≠ 0 := fun e => h ((hZ z).mpr ⟨hz,e⟩)
      refine ⟨F / factors Z d, (hc z hz).div hP.continuousWithinAt hP0,
        div_ne_zero hF0 hP0,?_⟩
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hP.continuousAt.eventually_ne hP0] with w hw
      rw [Pi.div_apply,mul_div_cancel₀ _ hw]
  choose! f hf hn he using localQ
  let G := fun z => f z z
  have hG (z : ℂ) (hz : z ∈ D) : F z = factors Z d z * G z :=
    (he z hz).self_of_nhdsWithin hz
  refine ⟨G,?_,fun z hz => ⟨hn _ hz,hG _ hz⟩⟩
  intro z hz
  refine (hf z hz).congr_of_eventuallyEq ?_ rfl
  have ev : ∀ᶠ w in 𝓝 z, w ∉ Z.erase z :=
    (Z.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
  filter_upwards [he z hz, self_mem_nhdsWithin,
    ev.filter_mono nhdsWithin_le_nhds] with w hw hwD hwZ
  by_cases e : w = z
  · subst w; rfl
  · have hP := factors_ne d (show w ∉ Z from fun h => hwZ (Finset.mem_erase.mpr ⟨e,h⟩))
    exact mul_left_cancel₀ hP ((hG w hwD).symm.trans hw)

private theorem lifted_log {G : ℂ → ℂ} (hc : ContinuousOn G D)
    (hn : ∀ z ∈ D, G z ≠ 0) : ∃ L : C(D,ℂ), ∀ z : D, exp (L z) = G z := by
  let z₀ : D := ⟨0,by simp [D]⟩
  let _ : ContractibleSpace D :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨_,z₀.property⟩
  let _ : LocallyPathConnectedSpace D :=
    (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace ℂ
  let f : C(D,ℂ) := ⟨D.domRestrict G, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have he : exp (log (G z₀)) = f z₀ := exp_log (hn _ z₀.property)
  obtain ⟨L,⟨_,hL⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f he
    (fun z => hn _ z.property)
  exact ⟨L,fun z => congrFun hL z⟩

private def linearLog (z : ℂ) (x : ℝ) : ℂ :=
  turn * x + log (1 + (-z / rim x))

private theorem linearLog_spec {z : ℂ} (hz : z ∈ U) :
    Continuous (linearLog z) ∧ (∀ x, exp (linearLog z x) = rim x - z) ∧
      linearLog z 1 - linearLog z 0 = turn := by
  have h (x : ℝ) : 1 + (-z / rim x) ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    simpa [norm_div,U] using hz
  have ne (x : ℝ) : rim x ≠ 0 := exp_ne_zero _
  refine ⟨Continuous.add (by fun_prop) (Continuous.clog
    (continuous_const.add (continuous_const.div rim_continuous ne)) h),?_,?_⟩
  · intro x
    rw [linearLog,exp_add,exp_log (slitPlane_ne_zero (h x))]
    change rim x * _ = _
    rw [mul_add,mul_one,mul_div_cancel₀ _ (ne x),sub_eq_add_neg]
  · simp [linearLog,rim,turn,exp_two_pi_mul_I]

/-- Argument principle with continuous boundary data. There is no
smoothness assumption at the vertices of the cut polygon. The proof
removes the interior zeros, lifts the residual nonvanishing function
to a logarithm on the whole disk, and computes the change for each
linear factor on the unit circle. -/
theorem argument_principle (hc : ContinuousOn F D) (ha : AnalyticOnNhd ℂ F U)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → F z ≠ 0) :
    ∃ (Z : Finset ℂ) (d : ℂ → ℕ) (L : ℝ → ℂ),
      (∀ z, z ∈ Z ↔ z ∈ D ∧ F z = 0) ∧
      (∀ z ∈ Z, z ∈ U ∧ analyticOrderAt F z = d z) ∧
      Continuous L ∧ (∀ x, exp (L x) = F (rim x)) ∧
      L 1 - L 0 = turn * (∑ z ∈ Z, d z : ℕ) := by
  obtain ⟨Z,hZ,hf⟩ := finite_zeros hc ha hn
  let d := fun z => (analyticOrderAt F z).toNat
  have ho : ∀ z ∈ Z, z ∈ U ∧ analyticOrderAt F z = d z :=
    fun z hz => ⟨(hf z hz).1,(ENat.natCast_toNat (hf z hz).2).symm⟩
  obtain ⟨G,hG,eG⟩ := divide_zeros hc ha Z d hZ ho
  obtain ⟨R,hR⟩ := lifted_log hG (fun z hz => (eG z hz).1)
  let r : ℝ → D := fun x => ⟨rim x,rim_mem x⟩
  have hr : Continuous r := rim_continuous.subtype_mk _
  have re : r 1 = r 0 := Subtype.ext (by simp [r,rim,turn,exp_two_pi_mul_I])
  let L : ℝ → ℂ := fun x =>
    (∑ z ∈ Z, (d z : ℂ) * linearLog z x) + R (r x)
  refine ⟨Z,d,L,hZ,ho,?_,?_,?_⟩
  · exact Continuous.add (continuous_finsetSum _ (fun z hz =>
      continuous_const.mul (linearLog_spec (ho z hz).1).1)) (R.continuous.comp hr)
  · intro x
    unfold L
    rw [exp_add,exp_sum,hR,(eG _ (rim_mem x)).2]
    congr 1
    unfold factors
    apply Finset.prod_congr rfl
    intro z hz
    rw [exp_nat_mul,(linearLog_spec (ho z hz).1).2.1]
  · unfold L
    rw [re,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [← mul_sub,(linearLog_spec (ho z hz).1).2.2,mul_comm]

end Disk

/-- Local uniform convergence gives continuity even at boundary points
where the curve of arguments need not admit analytic continuation. -/
theorem character_continuous (hp : (T.map im).PosDef) (a b : IntVec g) :
    Continuous (character T a b) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := ‖z‖ + 1
  obtain ⟨major,hs,hm⟩ := uniform_bound hp a b R
  let f := fun (k : IntVec g) (w : Vec g) => term T a b w k
  have hc : ∀ k, ContinuousOn (f k) (closedBall 0 R) := by
    intro k
    unfold f term exponent dotProduct
    fun_prop
  have h := continuousOn_tsum hc hs
    (fun k w hw => hm k w (by simpa using hw))
  exact h.continuousAt (closedBall_mem_nhds_of_mem (by simp [R]))

namespace TorusMap
variable [TopologicalSpace Y] {U : TorusMap Y T} {a b : IntVec g}

/-- A representation of the cut surface by a closed disk. `p` identifies
the boundary points and `v` is a continuous Abel lift on the disk.
The chart comparison in the interior is conformal, with an arbitrary
constant change of lift in each chart. The sides meet no zeros of the
section being counted. The cut may depend on the characteristic. -/
structure DiskCut (U : TorusMap Y T) (a b : IntVec g) where
  p : ℂ → Y
  v : ℂ → Vec g
  onto : ∀ y, ∃ z ∈ Disk.D, p z = y
  project : ∀ z ∈ Disk.D, ∃ m n, U.value (p z) = shift T (v z) m n
  continuous : ContinuousOn v Disk.D
  chart : ∀ z ∈ Disk.U, ∃ (w : ℂ → ℂ) (m n : IntVec g),
    AnalyticAt ℂ w z ∧ deriv w z ≠ 0 ∧ w z = U.chart (p z) (p z) ∧
    ∀ᶠ u in 𝓝 z, v u = shift T (U.lift (p z) (w u)) m n
  pairing : PairedSides T (v ∘ Disk.rim)
  avoid : ∀ z : ℂ, ‖z‖ = 1 → character T a b (v z) ≠ 0

theorem DiskCut.order (C : U.DiskCut a b) {z : ℂ} (hz : z ∈ Disk.U) :
    AnalyticAt ℂ (fun u => character T a b (C.v u)) z ∧
    analyticOrderAt (fun u => character T a b (C.v u)) z = U.ord a b (C.p z) := by
  obtain ⟨w,m,n,hw,hd,hz',h⟩ := C.chart _ hz
  let l := U.lift (C.p z) ∘ w
  have hl : AnalyticAt ℂ l z := (U.hol _).comp_of_eq hw hz'
  let H := fun u =>
    exp (Real.pi * I * (common T (l u) n + ((a ⬝ᵥ m - n ⬝ᵥ b : ℤ) : ℂ)))
  have hh : AnalyticAt ℂ H z := by
    obtain ⟨s,hs,hop,hz⟩ := _root_.mem_nhds_iff.mp hl.eventually_analyticAt
    refine DifferentiableOn.analyticAt (s:=s) ?_ (hop.mem_nhds hz)
    intro u hu
    have hu' := (hs hu).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    unfold H common dotProduct
    fun_prop
  have hf : AnalyticAt ℂ (U.sectionAt a b (C.p z)) (w z) := by
    rw [hz']; exact U.section_analytic _ _ _
  have e : (fun u => character T a b (C.v u)) =ᶠ[𝓝 z]
      H * (U.sectionAt a b (C.p z) ∘ w) := by
    filter_upwards [h] with u hu
    rw [hu,translate T U.symm]
    rfl
  have hw1 : analyticOrderAt (fun u => w u - w z) z = 1 := by
    rw [← ENat.natCast_one,analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (hw.fun_sub analyticAt_const)]
    simpa [iteratedDeriv_one,deriv_sub_const] using hd
  refine ⟨(hh.mul (hf.comp hw)).congr e.symm,?_⟩
  rw [analyticOrderAt_congr e,analyticOrderAt_mul hh (hf.comp hw),
    hh.analyticOrderAt_eq_zero.mpr (exp_ne_zero _),zero_add,hf.analyticOrderAt_comp hw,
    hw1,mul_one,hz']
  rfl

/-- The sheet containing the chosen lifts has exactly g zeros counted
with multiplicity. Their projections contain all zeros on the curve. -/
theorem DiskCut.degree (C : U.DiskCut a b) : DegreeBound (U.ord a b) g := by
  let F : ℂ → ℂ := fun z => character T a b (C.v z)
  have hc : ContinuousOn F Disk.D :=
    (character_continuous U.pos a b).comp_continuousOn C.continuous
  have ha : AnalyticOnNhd ℂ F Disk.U := fun _ hz => (C.order hz).1
  obtain ⟨Z,d,L,hZ,ho,hl,he,hcount⟩ :=
    Disk.argument_principle hc ha C.avoid
  refine degree_of_argument_principle C.pairing U.symm a b
    (C.continuous.comp_continuous Disk.rim_continuous Disk.rim_mem)
    hl he _ Z d C.p hcount ?_ ?_
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := C.onto y
    obtain ⟨m,n,hm⟩ := C.project z hz
    refine ⟨z,(hZ z).mpr ⟨hz,?_⟩,rfl⟩
    by_contra hn
    apply hy
    rw [U.order_zero,hm,translate T U.symm]
    exact mul_ne_zero (exp_ne_zero _) hn
  · intro z hz
    rw [← (C.order (ho z hz).1).2]
    exact (ho z hz).2

/-- It suffices to cut separately for each nonzero restriction. The
curves of cuts and the boundary parametrizations can all differ. -/
theorem degree_of_disk_cuts (U : TorusMap Y T)
    (cuts : ∀ a b, (∃ p, character T a b (U.value p) ≠ 0) →
      Nonempty (U.DiskCut a b)) : U.DegreeAtMostGenus := by
  intro a b h
  obtain ⟨C⟩ := cuts a b h
  exact C.degree

end TorusMap

end PolygonLift.Theta
#print axioms PolygonLift.Theta.paired_log_change
#print axioms PolygonLift.Theta.PairedSides.increment
#print axioms PolygonLift.Theta.degree_of_argument_principle
#print axioms PolygonLift.Theta.Disk.argument_principle
#print axioms PolygonLift.Theta.TorusMap.DiskCut.order
#print axioms PolygonLift.Theta.TorusMap.DiskCut.degree
#print axioms PolygonLift.Theta.TorusMap.degree_of_disk_cuts
