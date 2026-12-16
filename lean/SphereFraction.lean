module
public import SphereReflection
public import SphereChart
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Ring
@[expose] public section
open Set Filter Topology Polynomial
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift

abbrev SphereC := OnePoint ℂ

open scoped Classical in
def fraction (a b : ℂ) : SphereC := if b = 0 then ∞ else ↑(a / b)

theorem fraction_of_ne {a b : ℂ} (hb : b ≠ 0) : fraction a b = ↑(a / b) := by
  simp [fraction,hb]

theorem fraction_swap {a b : ℂ} (ha : a ≠ 0) :
    fraction a b = sphereInv (↑(b / a)) := by
  by_cases hb : b = 0
  · simp [fraction,hb]
  · rw [fraction_of_ne hb, sphereInv_coe (div_ne_zero hb ha), inv_div]

theorem fraction_cancel {a b c : ℂ} (hc : c ≠ 0) :
    fraction (a * c) (b * c) = fraction a b := by
  by_cases hb : b = 0
  · simp [fraction,hb]
  rw [fraction_of_ne (mul_ne_zero hb hc), fraction_of_ne hb, mul_div_mul_right _ _ hc]

theorem fraction_conj (a b : ℂ) :
    fraction (conj a) (conj b) = sphereConj (fraction a b) := by
  by_cases hb : b = 0
  · simp [fraction, hb]
  rw [fraction_of_ne (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr hb),
    fraction_of_ne hb, sphereConj_coe, map_div₀]

theorem polyAnalytic (P : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w => P.eval w) z :=
  (show Differentiable ℂ (fun w => P.eval w) from
    fun w => (P.hasDerivAt w).differentiableAt).analyticAt z

/-- An analytic coordinate on the target, chosen reciprocally at a pole. -/
theorem fraction_chart (P Q : ℂ[X]) (z : ℂ)
    (good : Q.eval z = 0 → P.eval z ≠ 0) :
    ∃ (g : ℂ → ℂ) (j : SphereC ≃ₜ SphereC), AnalyticAt ℂ g z ∧
      (fun w => fraction (P.eval w) (Q.eval w)) =ᶠ[𝓝 z] fun w => j ↑(g w) := by
  by_cases h : Q.eval z = 0
  · refine ⟨_, sphereInv, (polyAnalytic Q z).div (polyAnalytic P z) (good h), ?_⟩
    filter_upwards [(polyAnalytic P z).continuousAt.eventually_ne (good h)] with w hw
    exact fraction_swap hw
  · refine ⟨_, Homeomorph.refl _, (polyAnalytic P z).div (polyAnalytic Q z) h, ?_⟩
    filter_upwards [(polyAnalytic Q z).continuousAt.eventually_ne h] with w hw
    exact fraction_of_ne hw

def coord (e : SphereC ≃ₜ SphereC) (w : ℂ) := e (↑w)

theorem map_coord (e : SphereC ≃ₜ SphereC) (z : ℂ) :
    Filter.map (coord e) (𝓝 z) = 𝓝 (coord e z) := by
  change Filter.map (⇑e ∘ ((↑) : ℂ → SphereC)) (𝓝 z) = 𝓝 (e ↑z)
  rw [← Filter.map_map (m := ((↑) : ℂ → SphereC)) (m' := e),
      ← OnePoint.nhds_coe_eq, e.map_nhds_eq]

/-- At every point the rational function is both continuous and open,
even at ramification points. -/
theorem map_fraction (R : SphereC → SphereC) (hfin : ∀ t, (R ⁻¹' {t}).Finite)
    (i : SphereC ≃ₜ SphereC) (P Q : ℂ[X]) (z : ℂ)
    (good : Q.eval z = 0 → P.eval z ≠ 0)
    (eq : ∀ w, R (coord i w) = fraction (P.eval w) (Q.eval w)) :
    Filter.map R (𝓝 (coord i z)) = 𝓝 (R (coord i z)) := by
  obtain ⟨g,j,ha,hg⟩ := fraction_chart P Q z good
  have he : R ∘ coord i =ᶠ[𝓝 z] coord j ∘ g :=
    hg.mono (fun w hw => (eq w).trans hw)
  have hn : ¬ ∀ᶠ w in 𝓝 z, g w = g z := by
    intro h
    have mem : (coord i ⁻¹' (R ⁻¹' {R (coord i z)})) ∈ 𝓝 z := by
      filter_upwards [h,he] with w hw hew
      change R (coord i w) = R (coord i z)
      exact hew.trans ((congrArg (coord j) hw).trans he.eq_of_nhds.symm)
    exact infinite_of_mem_nhds z mem
      ((hfin _).preimage (i.injective.comp OnePoint.coe_injective).injOn)
  have ho := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have hm := le_antisymm ha.continuousAt.tendsto ho
  rw [← map_coord i z, Filter.map_map, Filter.map_congr he,
    ← Filter.map_map, hm, map_coord]
  exact congrArg nhds he.eq_of_nhds.symm

def evalSphere (P Q : ℂ[X]) (d : ℕ) (x : SphereC) : SphereC :=
  x.elim (fraction (P.coeff d) (Q.coeff d)) fun z => fraction (P.eval z) (Q.eval z)

theorem reflect_eq (P Q : ℂ[X]) (d : ℕ) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (z : ℂ) : evalSphere P Q d (coord sphereInv z) =
      fraction ((reflect d P).eval z) ((reflect d Q).eval z) := by
  by_cases hz : z = 0
  · subst z
    simp only [coord,sphereInv_zero,evalSphere,OnePoint.elim_infty,
      ← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h (A : ℂ[X]) (ha : A.natDegree ≤ d) :
      (reflect d A).eval z * (z⁻¹)^d = A.eval z⁻¹ := by
    simpa only [invOf_eq_inv, inv_inv, eval₂_id] using
      eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d A ha
  unfold coord
  rw [sphereInv_coe hz]
  change fraction _ _ = _
  rw [← h P hp, ← h Q hq, fraction_cancel (pow_ne_zero _ (inv_ne_zero hz))]

end PolygonLift
