module
public import EllipticRatio
public import SphereFraction
public import Mathlib.Topology.Connected.Clopen

/-! A nonconstant elliptic quotient of entire sections is a continuous,
open surjection onto the Riemann sphere. The compactness argument uses
lattice reduction, with no assumption that the period is purely imaginary. -/
@[expose] public section
open Set Topology Filter
open scoped OnePoint
namespace PolygonLift.Theta

lemma fraction_eq_iff_cross {a b c d : ℂ}
    (h : b = 0 → a ≠ 0) (k : d = 0 → c ≠ 0) :
    fraction a b = fraction c d ↔ a*d = c*b := by
  by_cases hb : b = 0
  · subst b
    simp [fraction,h rfl]
  by_cases hd : d = 0
  · subst d
    simp [fraction,hb,k rfl]
  rw [fraction_of_ne hb,fraction_of_ne hd,OnePoint.coe_eq_coe,div_eq_div_iff hb hd]

variable (f g : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
  (good : ∀ z, g z = 0 → f z ≠ 0)
  (nonconst : ∃ z w, fraction (f z) (g z) ≠ fraction (f w) (g w))

include hf hg good

/-- At each point either the identity or inversion is an analytic coordinate
for the quotient on a neighbourhood. -/
theorem entire_fraction_chart (z : ℂ) :
    ∃ (h : ℂ → ℂ) (j : SphereC ≃ₜ SphereC), AnalyticAt ℂ h z ∧
      (fun w => fraction (f w) (g w)) =ᶠ[𝓝 z] coord j ∘ h := by
  by_cases hz : g z = 0
  · refine ⟨_, sphereInv, (hg z).div (hf z) (good z hz), ?_⟩
    filter_upwards [(hf z).continuousAt.eventually_ne (good z hz)] with w hw
    exact fraction_swap hw
  · refine ⟨_,Homeomorph.refl _, (hf z).div (hg z) hz, ?_⟩
    filter_upwards [(hg z).continuousAt.eventually_ne hz] with w hw
    exact fraction_of_ne hw

include nonconst

/-- The projective quotient has no constant germ, by the identity theorem
applied to the cross products. -/
theorem entire_fraction_nonconstant (z : ℂ) :
    ¬ ∀ᶠ w in 𝓝 z, fraction (f w) (g w) = fraction (f z) (g z) := by
  intro hc
  have ha : AnalyticOnNhd ℂ (fun w => f w * g z) univ :=
    fun w _ => (hf w).mul analyticAt_const
  have hb : AnalyticOnNhd ℂ (fun w => f z * g w) univ :=
    fun w _ => analyticAt_const.mul (hg w)
  have he := ha.eq_of_eventuallyEq hb
    (hc.mono fun w h => (fraction_eq_iff_cross (good w) (good z)).mp h)
  have eq (w : ℂ) : fraction (f w) (g w) = fraction (f z) (g z) :=
    (fraction_eq_iff_cross (good w) (good z)).mpr (congrFun he w)
  obtain ⟨u,v,h⟩ := nonconst
  exact h ((eq u).trans (eq v).symm)

theorem entire_fraction_map_nhds (z : ℂ) :
    Filter.map (fun w => fraction (f w) (g w)) (𝓝 z) = 𝓝 (fraction (f z) (g z)) := by
  obtain ⟨h,j,ha,he⟩ := entire_fraction_chart f g hf hg good z
  have hn : ¬ ∀ᶠ w in 𝓝 z, h w = h z := by
    intro e
    apply entire_fraction_nonconstant f g hf hg good nonconst z
    filter_upwards [he,e] with w hw eq
    exact hw.trans ((congrArg (coord j) eq).trans he.eq_of_nhds.symm)
  have hh := le_antisymm ha.continuousAt.tendsto
    (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hn)
  rw [Filter.map_congr he,← Filter.map_map,hh,map_coord]
  exact congrArg nhds he.eq_of_nhds.symm

theorem elliptic_open : IsOpenMap (fun z => fraction (f z) (g z)) :=
  isOpenMap_iff_nhds_le.mpr fun z => (entire_fraction_map_nhds f g hf hg good nonconst z).ge

omit hf hg good nonconst in
theorem elliptic_onto {tau : ℂ} (ht : 0 < tau.im) (f g : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (good : ∀ z, g z = 0 → f z ≠ 0)
    (per : ∀ (z : ℂ) (m n : ℤ),
      fraction (f (z+m+tau*n)) (g (z+m+tau*n)) = fraction (f z) (g z))
    (nonconst : ∃ z w, fraction (f z) (g z) ≠ fraction (f w) (g w)) :
    let R := fun z => fraction (f z) (g z)
    Continuous R ∧ Function.Surjective R ∧ ∀ z, R z ≠ ∞ → AnalyticAt ℂ (planeChart ∘ R) z := by
  intro R
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun z =>
    (entire_fraction_map_nhds f g hf hg good nonconst z).le
  refine ⟨hc,?_,?_⟩
  · have eq : range R = R '' Metric.closedBall (0 : ℂ) (1 + tau.im) := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨z,rfl⟩
      obtain ⟨m,n,hm⟩ := lattice_reduce ht z
      exact ⟨_,hm,per z m n⟩
    have hc' : IsClosed (range R) := by
      rw [eq]
      exact ((isCompact_closedBall _ _).image hc).isClosed
    have ho := (elliptic_open f g hf hg good nonconst).isOpen_range
    have hall : range R = univ := IsClopen.eq_univ ⟨hc',ho⟩ (range_nonempty R)
    intro x
    change x ∈ range R
    rw [hall]
    exact mem_univ _
  · intro z hz
    have hn : g z ≠ 0 := by
      intro h
      exact hz (by simp [R,fraction,h])
    apply ((hf z).div (hg z) hn).congr
    filter_upwards [(hg z).continuousAt.eventually_ne hn] with w hw
    change f w / g w = planeChart (fraction (f w) (g w))
    rw [fraction_of_ne hw,planeChart_coe]

end PolygonLift.Theta
#print axioms PolygonLift.Theta.elliptic_open
#print axioms PolygonLift.Theta.elliptic_onto
