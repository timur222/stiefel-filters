module
public import EllipticCorners
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Existence of a rectangular modulus for two prescribed real endpoints.
We use the modular inversion formula at zero height and Gaussian domination
at infinite height. The intermediate value argument requires no monotonicity. -/
@[expose] public section
open Complex Topology Set Filter
open scoped Real ComplexConjugate
noncomputable section
namespace PolygonLift.Theta

private def term (d u h : ℝ) (n : ℤ) : ℂ :=
  exp (π*I*(d:ℂ)^2*(I*h)) * jacobiTheta₂_term n (d*(I*h)+u) (I*h)

private lemma norm_term (d u h : ℝ) (n : ℤ) :
    ‖term d u h n‖ = Real.exp (-(π*(n+d)^2)*h) := by
  rw [term,norm_mul,norm_exp,norm_jacobiTheta₂_term,← Real.exp_add]
  congr 1
  simp [mul_re,mul_im,pow_two]
  ring

private lemma dominated_limit (d u : ℝ) (g : ℤ → ℂ)
    (hg : ∀ n : ℤ, Tendsto (fun h => term d u h n) atTop (𝓝 (g n))) :
    Tendsto (fun h : ℝ => exp (π*I*(d:ℂ)^2*(I*h)) *
        jacobiTheta₂ (d*(I*h)+u) (I*h)) atTop (𝓝 (∑' n : ℤ, g n)) := by
  have hs : Summable (term d u 1) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).mul_left _
  simp_rw [jacobiTheta₂,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (f := term d u) hs.norm hg ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh n
  change ‖term d u h n‖ ≤ ‖term d u 1 n‖
  rw [norm_term,norm_term,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr (by positivity))

private lemma tendsto_term {d : ℝ} (u : ℝ) {n : ℤ} (hn : (n:ℝ)+d ≠ 0) :
    Tendsto (fun h => term d u h n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [norm_term]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.mpr (mul_pos Real.pi_pos (sq_pos_of_ne_zero hn))))

private lemma tendsto_jacobi (u : ℝ) :
    Tendsto (fun h : ℝ => jacobiTheta₂ u (I*h)) atTop (𝓝 1) := by
  have h := dominated_limit 0 u (fun n => if n = 0 then 1 else 0) (by
    intro n
    by_cases hn : n = 0
    · simp [hn,term,jacobiTheta₂_term]
    · rw [ite_eq_right hn]
      exact tendsto_term u (by simpa using hn))
  simpa using h

private lemma tendsto_shifted :
    Tendsto (fun h : ℝ => exp (π*I*(1/2:ℂ)^2*(I*h)) *
        jacobiTheta₂ ((1/2:ℂ)*(I*h)) (I*h)) atTop (𝓝 0) := by
  have h := dominated_limit (1/2) 0 (fun _ => 0) (by
    intro n
    apply tendsto_term
    intro hn
    have h2 : (2:ℝ)*n+1 = 0 := by linarith
    have : (2:ℤ)*n+1 = 0 := by exact_mod_cast h2
    omega)
  simpa using h

/-- The ratio of theta constants after modular inversion. The common
square-root factor cancels, including its branch. -/
theorem theta_ratio_S {τ : ℂ} (ht : 0 < τ.im) :
    theta10 τ / theta00 τ = jacobiTheta₂ (1/2) (-1/(2*τ)) /
      jacobiTheta₂ 0 (-1/(2*τ)) := by
  have hn : τ ≠ 0 := by rintro rfl; simp at ht
  let c := 1 / (-I * (2*τ)) ^ (1/2 : ℂ)
  have f : theta00 τ = c * jacobiTheta₂ 0 (-1/(2*τ)) := by
    rw [theta00_eq,jacobiTheta₂_functional_equation]
    simp [c]
  have g : theta10 τ = c * jacobiTheta₂ (1/2) (-1/(2*τ)) := by
    rw [theta10_eq,jacobiTheta₂_functional_equation]
    rw [show τ/(2*τ) = 1/2 by field_simp,
        show -(π:ℂ)*I*τ^2/(2*τ) = -(π*I*(τ/2)) by field_simp]
    change _ * (c * _ * _) = _
    rw [← mul_assoc,mul_left_comm _ c,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have h0 : theta00 τ ≠ 0 := constant₀₀_ne ht
  rw [f] at h0
  rw [g,f,mul_div_mul_left _ _ (left_ne_zero_of_mul h0)]

theorem tendsto_theta_ratio_top :
    Tendsto (fun h : ℝ => theta10 (I*h) / theta00 (I*h)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun h : ℝ => 2*h) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (tendsto_shifted.comp h2).div ((tendsto_jacobi 0).comp h2) one_ne_zero
  rw [zero_div] at h
  refine h.congr (fun x => ?_)
  simp only [Pi.div_apply,Function.comp_apply,theta10_eq,theta00_eq,ofReal_mul,ofReal_ofNat,ofReal_zero]
  ring_nf

theorem tendsto_theta_ratio_zero :
    Tendsto (fun h : ℝ => theta10 (I*h) / theta00 (I*h)) (𝓝[>] 0) (𝓝 1) := by
  have h2 : Tendsto (fun h : ℝ => (1/2)*h⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  have h := ((tendsto_jacobi (1/2)).comp h2).div ((tendsto_jacobi 0).comp h2) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hpos : 0 < x := hx
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : I * ((1/2:ℂ)*(x:ℂ)⁻¹) = -1/(2*(I*x)) := by
    field_simp [I_ne_zero]
    simp [I_sq]
  simp only [Pi.div_apply,Function.comp_apply,theta_ratio_S (τ := I*x) (by simpa using hpos),
    ofReal_div,ofReal_mul,ofReal_zero,ofReal_one,ofReal_ofNat,ofReal_inv,he]

theorem continuousOn_theta_ratio :
    ContinuousOn (fun h : ℝ => theta10 (I*h) / theta00 (I*h)) (Ioi 0) := by
  intro h hh
  have hh' : 0 < h := hh
  have ht : 0 < (I*h).im := by simpa using hh'
  have ht' : 0 < (2*(I*h)).im := by simpa using hh'
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.div ?_ ?_ (constant₀₀_ne ht)
  · simp_rw [theta10_eq]
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (continuousAt_jacobiTheta₂ (I*h) ht').comp
      (f := fun x : ℝ => (I*x,2*(I*x))) (by fun_prop)
  · simp_rw [theta00_eq]
    exact (continuousAt_jacobiTheta₂ 0 ht').comp
      (f := fun x : ℝ => (0,2*(I*x))) (by fun_prop)

/-- Every pair of positive endpoints a < b is realized by a rectangular
lattice. With the scale `cornerScale (I*h) a`, `cell_corners` gives ±a, ±b. -/
theorem exists_cell_corners {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ h : ℝ, 0 < h ∧ outerCorner (I*h) a = (b:ℂ) := by
  let r := fun h : ℝ => theta10 (I*h) / theta00 (I*h)
  let f := fun h => ((r h)^2).re
  have hc : ContinuousOn f (Ioi 0) :=
    continuous_re.comp_continuousOn (continuousOn_theta_ratio.pow 2)
  have ht : Tendsto f atTop (𝓝 0) := by
    have H := (continuous_re.tendsto _).comp (tendsto_theta_ratio_top.pow 2)
    simpa [f,r,Function.comp_def] using H
  have hz : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have H := (continuous_re.tendsto _).comp (tendsto_theta_ratio_zero.pow 2)
    simpa [f,r,Function.comp_def] using H
  have hb := ha.trans hab
  have hdiv : a/b ∈ Ioo (0:ℝ) 1 := ⟨div_pos ha hb, (div_lt_one hb).mpr hab⟩
  obtain ⟨h,hh,he⟩ := isPreconnected_Ioi.intermediate_value_Ioo
    (le_principal_iff.mpr (eventually_gt_atTop 0)) (le_principal_iff.mpr self_mem_nhdsWithin) hc ht hz hdiv
  have hh' : 0 < h := hh
  have hτ : 0 < (I*h).im := by simpa using hh'
  have hcτ : conj (I*h) = -(I*h) := by simp
  have hre : conj (r h ^ 2) = r h ^ 2 := by
    unfold r theta10 theta00
    rw [map_pow,map_div₀,character_zero_conj hcτ,character_zero_conj hcτ]
  have hi := congrArg Complex.im hre
  rw [conj_im] at hi
  have he' : (r h)^2 = (a:ℂ)/b := by
    rw [← ofReal_div]
    exact Complex.ext he (by rw [ofReal_im]; linarith)
  have h0 : theta00 (I*h) ≠ 0 := constant₀₀_ne hτ
  have h1 : theta10 (I*h) ≠ 0 := constant₁₀_ne hτ
  have hnb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold r at he'
  refine ⟨h,hh',?_⟩
  unfold outerCorner
  field_simp at he' ⊢
  linear_combination -he'

/-- Simultaneous existence of the rectangular period, the prescribed real
scale and the four finite corner values. -/
theorem exists_normalized_cell {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (h : ℝ) (s : ℂ), 0 < h ∧ s = cornerScale (I*h) a ∧ s ≠ 0 ∧ conj s = s ∧
      cell (I*h) s (1/4) = ↑(a:ℂ) ∧
      cell (I*h) s (-1/4) = ↑(-(a:ℂ)) ∧
      cell (I*h) s (1/4+I*h/2) = ↑(b:ℂ) ∧
      cell (I*h) s (-1/4+I*h/2) = ↑(-(b:ℂ)) := by
  obtain ⟨h,hh,he⟩ := exists_cell_corners ha hab
  obtain ⟨hs,hc,_⟩ := corner_normalization hh ha.ne'
  refine ⟨h,cornerScale (I*h) a,hh,rfl,hs,hc,?_⟩
  rw [← he]
  exact cell_corners (by simpa using hh) _

end PolygonLift.Theta
#print axioms PolygonLift.Theta.theta_ratio_S
#print axioms PolygonLift.Theta.tendsto_theta_ratio_top
#print axioms PolygonLift.Theta.tendsto_theta_ratio_zero
#print axioms PolygonLift.Theta.exists_cell_corners
#print axioms PolygonLift.Theta.exists_normalized_cell
