module
public import ThetaProjection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith

/-! Absolute and locally uniform convergence for any genus. Positive definiteness
of the imaginary part yields a uniform quadratic bound. A product of geometric
series then dominates the theta series on each bounded set of arguments. -/
@[expose] public section
open Matrix Complex Set Filter Topology
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ}

def term (T : Period g) (a b : IntVec g) (v : Vec g) (k : IntVec g) : ℂ :=
  exp (Real.pi * I * exponent T v a b k)

private theorem coercive {M : Matrix (Fin g) (Fin g) ℝ} (h : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin g → ℝ, δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  let S := Metric.sphere (0 : Fin g → ℝ) 1
  have pos (x : Fin g → ℝ) (hx : x ∈ S) : 0 < x ⬝ᵥ x := by
    have hn : x ≠ 0 := by
      intro he
      simp [S,he] at hx
    have hp : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    exact lt_of_le_of_ne hp (fun e => hn (dotProduct_self_eq_zero.mp e.symm))
  let f := fun x : Fin g → ℝ => (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)
  have hc : ContinuousOn f S := by
    unfold f
    apply ContinuousOn.div _ _ (fun x hx => (pos x hx).ne')
    all_goals
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
  obtain ⟨δ,hδ,hl⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' hc
    (a := 0) (fun x hx => div_pos (by
      have hn : x ≠ 0 := by intro he; simp [he] at hx
      simpa using h.dotProduct_mulVec_pos hn) (pos x hx))
  refine ⟨δ,hδ,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ S := by
    simp [S,u,norm_smul,norm_ne_zero_iff.mpr hx]
  have hq := (le_div_iff₀ (pos u hu)).mp (hl u hu)
  have hxu : ‖x‖ • u = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  rw [← hxu]
  simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  convert mul_le_mul_of_nonneg_left hq (sq_nonneg ‖x‖) using 1 <;> ring

private theorem product_summable {w : ℤ → ℝ} (hw : Summable w) (hn : ∀ i, 0 ≤ w i) :
    Summable (fun k : IntVec g => ∏ i, w (k i)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    let e := Fin.consEquiv (fun _ : Fin (g+1) => ℤ)
    rw [← e.summable_iff]
    apply (hw.mul_of_nonneg ih hn (fun k => Finset.prod_nonneg (fun _ _ => hn _))).congr
    rintro ⟨i,k⟩
    simp [e,Fin.prod_univ_succ]

private theorem lattice_summable :
    Summable (fun k : IntVec g => Real.exp (-Real.pi * ∑ i, |(k i : ℝ)|)) := by
  let w := fun i : ℤ => Real.exp (-Real.pi * |(i:ℝ)|)
  have h : Summable w := by
    apply Summable.of_nat_of_neg
    all_goals
      simpa [w,mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  apply (product_summable (g := g) h (fun i => (Real.exp_pos _).le)).congr
  intro k
  rw [Finset.mul_sum,Real.exp_sum]

private def offset (a k : IntVec g) : Fin g → ℝ := fun i => (k i : ℝ) + (a i : ℝ)/2

private theorem exponent_im (T : Period g) (a b k : IntVec g) (v : Vec g) :
    (exponent T v a b k).im =
      offset a k ⬝ᵥ (T.map im *ᵥ offset a k) + 2 * (offset a k ⬝ᵥ (fun i => (v i).im)) := by
  have he : embed k + (1/2 : ℂ) • embed a = fun i => (offset a k i : ℂ) := by
    funext j
    simp [offset,embed]
    ring
  unfold exponent
  rw [he]
  simp [mulVec,dotProduct,Complex.im_sum,embed]

private theorem coordinate_bound (δ R a k y : ℝ) (hd : 0 < δ) (hy : |y| ≤ R) :
    |k| - (|a|/2 + (1+2*R)^2/(4*δ)) ≤ δ*((k+a/2)*(k+a/2)) + 2*((k+a/2)*y) := by
  let x := k+a/2
  have hx : |k| ≤ |x|+|a|/2 := by
    calc |k| = |x-a/2| := by rw [show x - a/2 = k by unfold x; ring]
      _ ≤ |x| + |a/2| := abs_sub _ _
      _ = _ := by simp [abs_div]
  have hxy : -(x*y) ≤ |x| * R := calc
    _ ≤ |x*y| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have he : |x| * (1+2*R) - δ*(x*x) ≤ (1+2*R)^2/(4*δ) := by
    rw [le_div_iff₀ (by positivity)]
    have h := sq_nonneg (2*δ*|x| - (1+2*R))
    nlinarith [show δ^2 * |x|^2 = δ^2*x^2 by rw [sq_abs]]
  change |k| - _ ≤ δ*(x*x)+2*(x*y)
  linarith

theorem uniform_bound {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g) (R : ℝ) :
    ∃ major : IntVec g → ℝ, Summable major ∧
      ∀ (k : IntVec g) (v : Vec g), ‖v‖ ≤ R → ‖term T a b v k‖ ≤ major k := by
  obtain ⟨δ,hd,hδ⟩ := coercive hT
  let C := ∑ i, (|(a i : ℝ)|/2 + (1+2*R)^2/(4*δ))
  refine ⟨_, lattice_summable.mul_left (Real.exp (Real.pi*C)),fun k v hv => ?_⟩
  let u := offset a k
  let y := fun i => (v i).im
  have hc : (∑ i, |(k i : ℝ)|) - C ≤ δ * (u ⬝ᵥ u) + 2 * (u ⬝ᵥ y) := by
    unfold C dotProduct
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact coordinate_bound δ R _ _ _ hd
      ((abs_im_le_norm _).trans ((norm_le_pi_norm v i).trans hv))
  have hi : (∑ i, |(k i : ℝ)|) - C ≤ (exponent T v a b k).im := by
    rw [exponent_im]
    exact hc.trans (add_le_add_left (hδ u) _)
  rw [term,norm_exp,← Real.exp_add,Real.exp_le_exp]
  simp only [mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_im]
  nlinarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]

theorem summable_term {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g) (v : Vec g) :
    Summable (term T a b v) := by
  obtain ⟨_,hs,hm⟩ := uniform_bound hT a b ‖v‖
  exact hs.of_norm_bounded fun k => hm k v le_rfl

theorem uniform_character {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g) (R : ℝ) :
    TendstoUniformlyOn (fun s : Finset (IntVec g) => fun v => ∑ k ∈ s, term T a b v k)
      (character T a b) atTop (Metric.closedBall 0 R) := by
  obtain ⟨_,hs,hm⟩ := uniform_bound hT a b R
  exact tendstoUniformlyOn_tsum (f := fun k v => term T a b v k) hs
    fun k v hv => hm k v (by simpa using hv)

private theorem analytic_and_deriv {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g)
    {v : ℂ → Vec g} {z : ℂ} (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => character T a b (v w)) z ∧
    HasSum (fun k => deriv (fun w => term T a b (v w) k) z)
      (deriv (fun w => character T a b (v w)) z) := by
  let R := ‖v z‖ + 1
  obtain ⟨major,hs,hm⟩ := uniform_bound hT a b R
  have hn : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ v w ∧ ‖v w‖ < R :=
    hv.eventually_analyticAt.and (hv.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖v z‖ < R by unfold R; linarith)))
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp hn
  let F := fun k : IntVec g => fun w => term T a b (v w) k
  have hF : ∀ k, DifferentiableOn ℂ (F k) U := by
    intro k w hw
    have d := (hu hw).1.differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    unfold F term exponent dotProduct
    fun_prop
  have bound : ∀ k w, w ∈ U → ‖F k w‖ ≤ major k :=
    fun k w hw => hm k _ (hu hw).2.le
  exact ⟨(differentiableOn_tsum_of_summable_norm hs hF ho bound).analyticAt (ho.mem_nhds hz),
    hasSum_deriv_of_summable_norm hs hF ho bound hz⟩

/-- A theta function restricted to a holomorphic curve of arguments is analytic. -/
theorem analytic_character {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g)
    {v : ℂ → Vec g} {z : ℂ} (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => character T a b (v w)) z := (analytic_and_deriv hT a b hv).1

/-- The derivative series converges to the derivative of the sum. -/
theorem hasSum_character_deriv {T : Period g} (hT : (T.map im).PosDef) (a b : IntVec g)
    {v : ℂ → Vec g} {z : ℂ} (hv : AnalyticAt ℂ v z) :
    HasSum (fun k => deriv (fun w => term T a b (v w) k) z)
      (deriv (fun w => character T a b (v w)) z) := (analytic_and_deriv hT a b hv).2

end PolygonLift.Theta
#print axioms PolygonLift.Theta.summable_term
#print axioms PolygonLift.Theta.uniform_character
#print axioms PolygonLift.Theta.analytic_character
#print axioms PolygonLift.Theta.hasSum_character_deriv
