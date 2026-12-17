module
public import EllipticTile
public import EllipticFactors
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section
open Complex Topology Filter Matrix
open scoped Real
noncomputable section
namespace PolygonLift.Theta

/-- Conversion from the general characteristic series to Mathlib's
two-variable Jacobi theta function, with period 2τ and argument 2t. -/
theorem character₁_eq (a b : IntVec 1) (τ t : ℂ) :
    character (scalarPeriod τ) a b (fun _ => 2*t) =
      exp (Real.pi*I*((a 0:ℂ)^2*τ/2 + (a 0:ℂ)*(2*t+b 0/2))) *
        jacobiTheta₂ (2*t+(a 0:ℂ)*τ+b 0/2) (2*τ) := by
  let e : ℤ ≃ IntVec 1 :=
    ⟨fun n _ => n,fun v => v 0,fun _ => rfl,fun _ => funext (fun j => by
      fin_cases j; rfl)⟩
  rw [character, ←e.tsum_eq, jacobiTheta₂,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term,←exp_add]
  congr 1
  simp [exponent,embed,mulVec,dotProduct,e,scalarPeriod]
  ring

theorem character₁_analytic (a b : IntVec 1) {tau : ℂ} (ht : 0 < tau.im) (t : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => character (scalarPeriod tau) a b (fun _ => 2*w)) t := by
  simp_rw [character₁_eq]
  have h : Differentiable ℂ (jacobiTheta₂ · (2*tau)) :=
    fun z => differentiableAt_jacobiTheta₂_fst z (by simpa using ht)
  apply Differentiable.analyticAt
  exact Differentiable.mul (by fun_prop) (h.comp (by fun_prop))

private lemma upper_period {tau : ℂ} (ht : 0 < tau.im) : 0 < (2*tau).im := by
  simpa using ht

theorem numerator_zero_iff {tau : ℂ} (ht : 0 < tau.im) (t : ℂ) :
    character (scalarPeriod tau) 1 1 (fun _ => 2*t) = 0 ↔
      ∃ m n : ℤ, 2*t = (m:ℂ) + 2*tau*n := by
  rw [character₁_eq,mul_eq_zero_iff_left (exp_ne_zero _),Factors.jacobi_zero _ (upper_period ht)]
  simp only [Pi.one_apply,Int.cast_one,one_mul]
  constructor
  · rintro ⟨k,m,h⟩
    refine ⟨m,-k-1,?_⟩
    push_cast
    linear_combination h
  · rintro ⟨m,n,h⟩
    refine ⟨-n-1,m,?_⟩
    push_cast
    linear_combination h

theorem denominator_zero_iff {tau : ℂ} (ht : 0 < tau.im) (t : ℂ) :
    character (scalarPeriod tau) 0 1 (fun _ => 2*t) = 0 ↔
      ∃ m n : ℤ, 2*t = tau + (m:ℂ) + 2*tau*n := by
  rw [character₁_eq,mul_eq_zero_iff_left (exp_ne_zero _),Factors.jacobi_zero _ (upper_period ht)]
  simp only [Pi.one_apply,Int.cast_one,Pi.zero_apply,Int.cast_zero,zero_mul,add_zero]
  constructor
  · rintro ⟨k,m,h⟩
    refine ⟨m,-k-1,?_⟩
    push_cast
    linear_combination h
  · rintro ⟨m,n,h⟩
    refine ⟨-n-1,m,?_⟩
    push_cast
    linear_combination h

theorem no_common_zero {tau : ℂ} (ht : 0 < tau.im) (t : ℂ)
    (hn : character (scalarPeriod tau) 1 1 (fun _ => 2*t) = 0) :
    character (scalarPeriod tau) 0 1 (fun _ => 2*t) ≠ 0 := by
  intro hd
  obtain ⟨m,n,h⟩ := (numerator_zero_iff ht t).mp hn
  obtain ⟨l,k,g⟩ := (denominator_zero_iff ht t).mp hd
  have he := congrArg Complex.im (h.symm.trans g)
  simp [mul_im] at he
  have ho : (2:ℝ)*n = 1+2*k := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  have : (2:ℤ)*n=1+2*k := by exact_mod_cast ho
  omega

theorem constant₀₀_ne {tau : ℂ} (ht : 0 < tau.im) :
    character (scalarPeriod tau) 0 0 0 ≠ 0 := by
  intro h
  have hh : character (scalarPeriod tau) 0 0 (fun _ => 2*(0:ℂ)) = 0 := by rw [mul_zero]; exact h
  rw [character₁_eq,mul_eq_zero_iff_left (exp_ne_zero _),Factors.jacobi_zero _ (upper_period ht)] at hh
  obtain ⟨k,m,he⟩ := hh
  have hi := congrArg Complex.im he
  simp [mul_im] at hi
  have he' : (k:ℝ)+1/2 = 0 := by
    simpa [ht.ne'] using hi
  have h2 : (2:ℝ)*k+1=0 := by linarith
  have : (2:ℤ)*k+1=0 := by exact_mod_cast h2
  omega

theorem constant₁₀_ne {tau : ℂ} (ht : 0 < tau.im) :
    character (scalarPeriod tau) 1 0 0 ≠ 0 := by
  intro h
  have hh : character (scalarPeriod tau) 1 0 (fun _ => 2*(0:ℂ)) = 0 := by rw [mul_zero]; exact h
  rw [character₁_eq,mul_eq_zero_iff_left (exp_ne_zero _),Factors.jacobi_zero _ (upper_period ht)] at hh
  obtain ⟨k,m,he⟩ := hh
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp [mul_im] at hi
  have he' : (k:ℝ) = -1 := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  simp [mul_re,he'] at hr
  have h2 : (2:ℝ)*m+1=0 := by linarith
  have : (2:ℤ)*m+1=0 := by exact_mod_cast h2
  omega

theorem character₁_simple (a b : IntVec 1) {tau : ℂ} (ht : 0 < tau.im) {t : ℂ}
    (hz : character (scalarPeriod tau) a b (fun _ => 2*t) = 0) :
    deriv (fun w : ℂ => character (scalarPeriod tau) a b (fun _ => 2*w)) t ≠ 0 := by
  let f := fun w : ℂ => exp (Real.pi*I*((a 0:ℂ)^2*tau/2 + (a 0:ℂ)*(2*w+b 0/2)))
  let z := fun w : ℂ => 2*w+(a 0:ℂ)*tau+b 0/2
  let j := fun w : ℂ => jacobiTheta₂ w (2*tau)
  have hc : (fun w : ℂ => character (scalarPeriod tau) a b (fun _ => 2*w)) =
      fun w => f w * j (z w) := funext (character₁_eq a b tau)
  have ha : Differentiable ℂ f := by unfold f; fun_prop
  have hd : HasDerivAt z 2 t :=
    ((((hasDerivAt_id' t).const_mul 2).add_const ((a 0:ℂ)*tau)).add_const ((b 0:ℂ)/2)).congr_deriv
      (by ring)
  have hj : DifferentiableAt ℂ j (z t) :=
    differentiableAt_jacobiTheta₂_fst _ (upper_period ht)
  have h0 : j (z t) = 0 := by
    rw [character₁_eq,mul_eq_zero_iff_left (exp_ne_zero _)] at hz
    exact hz
  have h1 : deriv j (z t) ≠ 0 := Factors.jacobi_simple (upper_period ht) h0
  have h2 := (ha t).hasDerivAt.mul (hj.hasDerivAt.comp t hd)
  rw [hc]
  change deriv (f * (j ∘ z)) t ≠ 0
  rw [h2.deriv,Function.comp_apply,h0,mul_zero,zero_add]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero h1 (by norm_num))

theorem numerator_simple {tau : ℂ} (ht : 0 < tau.im) {t : ℂ}
    (hz : character (scalarPeriod tau) 1 1 (fun _ => 2*t) = 0) :
    deriv (fun w : ℂ => character (scalarPeriod tau) 1 1 (fun _ => 2*w)) t ≠ 0 :=
  character₁_simple 1 1 ht hz

theorem denominator_simple {tau : ℂ} (ht : 0 < tau.im) {t : ℂ}
    (hz : character (scalarPeriod tau) 0 1 (fun _ => 2*t) = 0) :
    deriv (fun w : ℂ => character (scalarPeriod tau) 0 1 (fun _ => 2*w)) t ≠ 0 :=
  character₁_simple 0 1 ht hz

end PolygonLift.Theta
#print axioms PolygonLift.Theta.numerator_zero_iff
#print axioms PolygonLift.Theta.denominator_zero_iff
#print axioms PolygonLift.Theta.no_common_zero
#print axioms PolygonLift.Theta.constant₀₀_ne
#print axioms PolygonLift.Theta.constant₁₀_ne
#print axioms PolygonLift.Theta.numerator_simple
#print axioms PolygonLift.Theta.denominator_simple
