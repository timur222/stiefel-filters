module
public import SphereFraction
public import FibreCount
public import TileGluing

/-! A reduced real fraction gives the sphere map and the finite set of values
to be avoided by the interior of a cut tile. -/
@[expose] public section
open Set Filter Topology Polynomial
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift

structure RealFraction where
  P : ℂ[X]
  Q : ℂ[X]
  cop : IsCoprime P Q
  pos : 0 < max P.natDegree Q.natDegree
  realP : P.map (starRingEnd ℂ) = P
  realQ : Q.map (starRingEnd ℂ) = Q

namespace RealFraction
variable (F : RealFraction)

abbrev degree := max F.P.natDegree F.Q.natDegree

/-- Start directly from coprime polynomials with real coefficients. -/
def ofReal (p q : ℝ[X]) (hc : IsCoprime p q)
    (hd : 0 < max p.natDegree q.natDegree) : RealFraction := by
  let i := algebraMap ℝ ℂ
  have real (a : ℝ[X]) : (a.map i).map (starRingEnd ℂ) = a.map i := by
    ext k
    simp [coeff_map,i]
  refine ⟨p.map i,q.map i,hc.map (mapRingHom i),?_,real p,real q⟩
  simpa only [natDegree_map] using hd

@[simp] theorem degree_ofReal (p q : ℝ[X]) (hc : IsCoprime p q)
    (hd : 0 < max p.natDegree q.natDegree) :
    (ofReal p q hc hd).degree = max p.natDegree q.natDegree := by
  simp only [degree, ofReal,natDegree_map]

def W := F.P.derivative * F.Q - F.P * F.Q.derivative
def R : SphereC → SphereC := evalSphere F.P F.Q F.degree

theorem W_ne : F.W ≠ 0 := wronskian_ne_zero _ _ F.cop F.pos

theorem at_pole (z : ℂ) (hz : F.Q.eval z = 0) : F.P.eval z ≠ 0 := by
  intro he
  have hc := F.cop.map (evalRingHom z)
  change IsCoprime (F.P.eval z) (F.Q.eval z) at hc
  simp [he,hz] at hc

theorem at_infty (hz : F.Q.coeff F.degree = 0) : F.P.coeff F.degree ≠ 0 := by
  have hp : F.P ≠ 0 := by
    intro h
    exact F.W_ne (by simp [W,h])
  have hq : F.Q ≠ 0 := by
    intro h
    exact F.W_ne (by simp [W,h])
  rcases le_total F.Q.natDegree F.P.natDegree with h|h
  · rw [degree,max_eq_left h,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  · rw [degree,max_eq_right h,coeff_natDegree] at hz
    exact (leadingCoeff_ne_zero.mpr hq hz).elim

theorem eq_value (z t : ℂ) :
    F.R (↑z) = ↑t ↔ (F.P - C t * F.Q).eval z = 0 := by
  change fraction _ _ = _ ↔ _
  by_cases hz : F.Q.eval z = 0
  · simp [fraction,hz,F.at_pole z hz]
  rw [fraction_of_ne hz, OnePoint.coe_eq_coe, div_eq_iff hz]
  simp [sub_eq_zero]

theorem finite_fibre (t : SphereC) : (F.R ⁻¹' {t}).Finite := by
  suffices hh : {z : ℂ | F.R (↑z) = t}.Finite by
    apply ((hh.image ((↑) : ℂ → SphereC)).insert (∞ : SphereC)).subset
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z => exact Or.inr ⟨z,hx,rfl⟩
  induction t using OnePoint.rec with
  | infty =>
    have hq : F.Q ≠ 0 := by
      intro h
      exact F.W_ne (by simp [W,h])
    apply (finite_setOfPred_isRoot hq).subset
    intro z hz
    change fraction (F.P.eval z) (F.Q.eval z) = ∞ at hz
    by_contra hn
    rw [fraction_of_ne (show F.Q.eval z ≠ 0 from hn)] at hz
    exact OnePoint.coe_ne_infty _ hz
  | coe t =>
    have h : F.P - C t * F.Q ≠ 0 := by
      intro h
      apply F.W_ne
      unfold W
      rw [sub_eq_zero.mp h, derivative_mul, derivative_C]
      ring
    exact (finite_setOfPred_isRoot h).subset (fun z hz => (F.eq_value z t).mp hz)

theorem map_nhds (x : SphereC) : Filter.map F.R (𝓝 x) = 𝓝 (F.R x) := by
  induction x using OnePoint.rec with
  | coe z =>
    exact map_fraction F.R F.finite_fibre (Homeomorph.refl _) F.P F.Q z
      (F.at_pole z) (fun _ => rfl)
  | infty =>
    have h := map_fraction F.R F.finite_fibre sphereInv
      (reflect F.degree F.P) (reflect F.degree F.Q) 0 (by
        simpa only [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero] using F.at_infty)
      (reflect_eq _ _ _ (le_max_left _ _) (le_max_right _ _))
    simpa only [coord,sphereInv_zero] using h

def sphereMap : C(SphereC, SphereC) :=
  ⟨F.R, continuous_iff_continuousAt.mpr fun x => (F.map_nhds x).le⟩

theorem isOpen : IsOpenMap F.R := isOpenMap_iff_nhds_le.mpr fun x => (F.map_nhds x).ge

theorem symmetry (x : SphereC) : F.R (sphereConj x) = sphereConj (F.R x) := by
  have ev (A : ℂ[X]) (h : A.map (starRingEnd ℂ) = A) (z : ℂ) :
      A.eval (conj z) = conj (A.eval z) := by
    simpa only [← eval_map,h] using (eval₂_at_apply (p := A) (starRingEnd ℂ) z)
  have cf (A : ℂ[X]) (h : A.map (starRingEnd ℂ) = A) (i : ℕ) :
      A.coeff i = conj (A.coeff i) := by
    simpa only [coeff_map] using (congrArg (fun p : ℂ[X] => p.coeff i) h).symm
  induction x using OnePoint.rec with
  | infty =>
    change fraction (F.P.coeff F.degree) (F.Q.coeff F.degree) = sphereConj _
    exact (congrArg₂ fraction (cf _ F.realP _) (cf _ F.realQ _)).trans (fraction_conj _ _)
  | coe z =>
    change fraction (F.P.eval (conj z)) (F.Q.eval (conj z)) = sphereConj _
    rw [ev _ F.realP, ev _ F.realQ, fraction_conj]
    rfl

/-- A finite superset of the branch values. We exclude infinity and the
value there to use only the ordinary polynomial equation on the open tile. -/
def excluded : Set SphereC := insert ∞ (insert (F.R ∞)
    ((fun z : ℂ => F.R (↑z)) '' {z | F.W.IsRoot z}))

theorem excluded_finite : F.excluded.Finite :=
  (((finite_setOfPred_isRoot F.W_ne).image _).insert _).insert _

theorem finite_point {x : SphereC} (h : F.R x ∉ F.excluded) : x ≠ ∞ := by
  rintro rfl
  exact h (Or.inr (Or.inl rfl))

theorem regular_point {z : ℂ} (h : F.R (↑z) ∉ F.excluded) :
    F.P.derivative.eval z * F.Q.eval z - F.P.eval z * F.Q.derivative.eval z ≠ 0 := by
  intro e
  apply h
  exact Or.inr (Or.inr ⟨z,by simpa [IsRoot,W] using e,rfl⟩)

theorem regularOver {U : Set SphereC} (avoid : ∀ t ∈ U, t ∉ F.excluded) :
    RegularOver F.R U := by
  intro x hx
  have he := avoid _ hx
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (F.finite_point he)
  have hq : F.Q.eval z ≠ 0 := by
    intro hz
    exact he (Or.inl (by simp [R,evalSphere,fraction,hz]))
  have hf : F.R (↑z) = ↑(F.P.eval z / F.Q.eval z) := fraction_of_ne hq
  refine ⟨planeChart,planeChart,
    (F.P.derivative.eval z * F.Q.eval z - F.P.eval z * F.Q.derivative.eval z) /
      (F.Q.eval z)^2, coe_mem_planeChart _, hf.symm ▸ coe_mem_planeChart _,
      div_ne_zero (F.regular_point he) (pow_ne_zero _ hq), ?_⟩
  rw [planeChart_coe]
  apply ((F.P.hasStrictDerivAt z).div (F.Q.hasStrictDerivAt z) hq).congr_of_eventuallyEq
  filter_upwards [(polyAnalytic F.Q z).continuousAt.eventually_ne hq] with w hw
  change F.P.eval w / F.Q.eval w = planeChart (fraction (F.P.eval w) (F.Q.eval w))
  rw [fraction_of_ne hw, planeChart_coe]

theorem lead_ne {t : ℂ} (he : (↑t : SphereC) ∉ F.excluded) :
    F.P.coeff F.degree - t * F.Q.coeff F.degree ≠ 0 := by
  intro hz
  have hh := sub_eq_zero.mp hz
  have hq : F.Q.coeff F.degree ≠ 0 := by
    intro h
    exact F.at_infty h (hh.trans (by rw [h, mul_zero]))
  apply he
  refine Or.inr (Or.inl ?_)
  change (↑t : SphereC) = fraction _ _
  rw [fraction_of_ne hq, OnePoint.coe_eq_coe]
  exact ((div_eq_iff hq).mpr hh).symm

/-- Count a regular fibre on the sphere from the roots of P - t Q. -/
def enumerate (t : SphereC) (he : t ∉ F.excluded) :
    Fin F.degree ≃ {x : SphereC // F.R x = t} := by
  have ht : t ≠ ∞ := fun e => he (Or.inl e)
  let a := (OnePoint.ne_infty_iff_exists.mp ht).choose
  have ha : (↑a : SphereC) = t := (OnePoint.ne_infty_iff_exists.mp ht).choose_spec
  have hn : (↑a : SphereC) ∉ F.excluded := ha.symm ▸ he
  let e := fibreEquiv F.P F.Q a (F.lead_ne hn) (fun z hz =>
    F.regular_point (by rwa [(F.eq_value z a).mpr hz]))
  let embed : {z : ℂ // (F.P - C a * F.Q).eval z = 0} → {x : SphereC // F.R x = t} :=
    fun z => ⟨↑z.val, ((F.eq_value z.val a).mpr z.property).trans ha⟩
  refine e.trans (Equiv.ofBijective embed ⟨?_,?_⟩)
  · intro x y heq
    exact Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val heq))
  · rintro ⟨x,hx⟩
    have hh : F.R x ∉ F.excluded := by rwa [hx]
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (F.finite_point hh)
    exact ⟨⟨z,(F.eq_value z a).mp (hx.trans ha.symm)⟩,rfl⟩

/-- The remaining input is the cut tile. No assumption on the number, continuity
or extent of its lifted sheets is needed. -/
structure Tile (F : RealFraction) (K : Type) [TopologicalSpace K] where
  S : C(K, SphereC)
  D : Set K
  base : D
  dense : Dense D
  upper : ∀ u ∈ D, 0 < sphereHeight (S u)
  interior_fibre : ∀ u ∈ D, ∀ v, S u = S v → u = v
  target_dense : Dense (S '' D ∪ sphereConj '' (S '' D))
  avoids : ∀ u ∈ D, S u ∉ F.excluded
  traces : ConnectedTraces D
  simply : SimplyConnectedSpace D
  locally : LocallyPathConnectedSpace D


/-- A parametrisation of a cut tile on a fixed compact model K with interior D.
Interior points have no other representatives, including on the boundary. -/
structure CutMap (K : Type) [TopologicalSpace K] (D : Set K) where
  map : C(K, K)
  onto : Function.Surjective map
  into : MapsTo map D D
  single : ∀ x ∈ D, ∀ y, map x = map y → x = y

/-- A single slit operation suffices, independently of the size of the
exceptional set. Work in the parameter space, where the previous cuts
have separate banks. -/
theorem avoid_finite {K : Type} [TopologicalSpace K] {D : Set K}
    (cut : ∀ x ∈ D, ∃ g : CutMap K D, x ∉ g.map '' D)
    (S : C(K, SphereC)) (inj : ∀ x ∈ D, ∀ y, S x = S y → x = y)
    (E : Set SphereC) (fin : E.Finite) :
    ∃ g : CutMap K D, ∀ x ∈ D, S (g.map x) ∉ E := by
  induction E, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨ContinuousMap.id _, Function.surjective_id, fun _ h => h,
      fun _ _ _ e => e⟩, fun _ _ => notMem_empty _⟩
  | @insert a E _ _ ih =>
    obtain ⟨g,hg⟩ := ih
    by_cases h : ∃ x ∈ D, S (g.map x) = a
    · obtain ⟨u,hu,heu⟩ := h
      obtain ⟨k,hk⟩ := cut u hu
      let p : CutMap K D := ⟨g.map.comp k.map, g.onto.comp k.onto,
        g.into.comp k.into, fun x hx y e =>
          k.single x hx y (g.single _ (k.into hx) _ e)⟩
      refine ⟨p,fun x hx he => ?_⟩
      rcases he with e|e
      · have eq := inj (g.map u) (g.into hu) (g.map (k.map x)) (heu.trans e.symm)
        exact hk ⟨x,hx,(g.single _ hu _ eq).symm⟩
      · exact hg _ (k.into hx) e
    · exact ⟨g, fun x hx he => he.elim (fun e => h ⟨x,hx,e⟩) (hg x hx)⟩

/-- Reduce the tile hypothesis to the uncut model and a one-point slit. -/
theorem exists_tile {K : Type} [TopologicalSpace K] {D : Set K}
    [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (S : C(K, SphereC)) (base : D) (dense : Dense D)
    (upper : ∀ u ∈ D, 0 < sphereHeight (S u))
    (inj : ∀ u ∈ D, ∀ v, S u = S v → u = v)
    (total : Dense (S '' D ∪ sphereConj '' (S '' D)))
    (traces : ConnectedTraces D)
    (cut : ∀ x ∈ D, ∃ g : CutMap K D, x ∉ g.map '' D) :
    Nonempty (Tile F K) := by
  obtain ⟨g,avoid⟩ := avoid_finite cut S inj F.excluded F.excluded_finite
  let L := S.comp g.map
  refine ⟨⟨L, D, base, dense, fun u hu => upper _ (g.into hu),
    fun u hu v he => g.single _ hu _ (inj _ (g.into hu) _ he), ?_,
    avoid, traces, inferInstance, inferInstance⟩⟩
  let B := L '' D ∪ sphereConj '' (L '' D)
  have incl (f : C(SphereC, SphereC)) (h : ∀ u ∈ D, f (L u) ∈ B)
      (x : K) : f (S x) ∈ closure B := by
    obtain ⟨y,rfl⟩ := g.onto x
    exact closure_minimal (s := D) (t := (f ∘ L) ⁻¹' closure B)
      (fun z hz => subset_closure (h z hz))
      (isClosed_closure.preimage (f.continuous.comp L.continuous)) (dense y)
  intro x
  apply closure_minimal _ isClosed_closure (total x)
  rintro _ (⟨u,_,rfl⟩|⟨_,⟨u,_,rfl⟩,rfl⟩)
  · exact incl (ContinuousMap.id _) (fun z hz => Or.inl ⟨z,hz,rfl⟩) u
  · exact incl sphereConj (fun z hz => Or.inr ⟨_,⟨z,hz,rfl⟩,rfl⟩) u

variable {F : RealFraction} {K : Type} [TopologicalSpace K] (T : Tile F K)

def Tile.atlas : Atlas SphereC K F.degree :=
  letI := T.simply
  letI := T.locally
  fromCover sphereHeight sphereConj F.sphereMap sphereConj_inv sphereHeight_neg
    sphereConj_fixed F.symmetry F.isOpen T.S T.D T.base T.dense T.upper
    T.interior_fibre T.target_dense
    (F.regularOver (by rintro _ ⟨u,hu,rfl⟩; exact T.avoids u hu))
    (F.enumerate _ (T.avoids _ T.base.property)) F.finite_fibre T.traces

/-- On the compactified half-plane the rational function is recovered from
the quotient of exactly max(deg P, deg Q) closed tiles. -/
theorem Tile.reconstruct [CompactSpace K] (x : {x : SphereC // 0 ≤ sphereHeight x}) :
    F.R x.val = T.atlas.L (T.atlas.Xmap.symm x) := T.atlas.reconstruction x

end RealFraction
end PolygonLift

#print axioms PolygonLift.RealFraction.ofReal
#print axioms PolygonLift.RealFraction.excluded_finite
#print axioms PolygonLift.RealFraction.enumerate
#print axioms PolygonLift.RealFraction.exists_tile
#print axioms PolygonLift.RealFraction.Tile.reconstruct
