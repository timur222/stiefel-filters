module
public import Mathlib.Analysis.Complex.RemovableSingularity

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.Conformal

/-! Local conformality of a lifted tile in regular complex charts. -/
@[expose] public section
open Filter Topology
namespace PolygonLift

/-- At a regular point the derivative of the lift is determined by the two maps.
This applies in any local chart, including a seam where both derivatives are nonzero. -/
theorem regular_conformal {R b S : ℂ → ℂ} {u r s : ℂ}
    (hb : ContinuousAt b u)
    (hR : HasDerivAt R r (b u)) (hr : r ≠ 0)
    (hS : HasDerivAt S s u) (hs : s ≠ 0)
    (eq : R ∘ b =ᶠ[𝓝 u] S) :
    HasDerivAt b (s / r) u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  have hd := HasDerivAt.of_comp_left hb hR hS hr eq
  have hn : deriv b u ≠ 0 := hd.deriv.symm ▸ div_ne_zero hs hr
  exact ⟨hd, hn, hd.differentiableAt.conformalAt hn⟩

/-- A transition between two complex disc charts which is conformal away
from their common centre is conformal at that centre as well. We use both
directions of the homeomorphism so that nonvanishing is also obtained. -/
theorem conformal_at_vertex (b : OpenPartialHomeomorph ℂ ℂ) {u : ℂ}
    (hu : u ∈ b.source)
    (reg : ∀ᶠ z in 𝓝[≠] u, DifferentiableAt ℂ b z ∧ deriv b z ≠ 0) :
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  have ha := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (reg.mono (fun _ hz => hz.1)) (b.continuousAt hu)
  have bu := b.map_source hu
  have inv := b.symm.continuousAt bu
  have t : Tendsto b.symm (𝓝[≠] b u) (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := inv.tendsto
      rw [b.left_inv hu] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (b.eventually_right_inverse bu)]
        with z hz he
      intro eq
      exact hz (he.symm.trans (congrArg b eq))
  have di : ∀ᶠ y in 𝓝[≠] b u, DifferentiableAt ℂ b.symm y := by
    filter_upwards [t.eventually reg,
        eventually_nhdsWithin_of_eventually_nhds (b.open_target.eventually_mem bu)]
        with y hy htarget
    exact (b.hasDerivAt_symm htarget hy.2 hy.1.hasDerivAt).differentiableAt
  have hi := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt di inv
  have nn : deriv b u ≠ 0 := by
    intro he
    have d := ha.differentiableAt.hasDerivAt
    rw [he] at d
    exact not_differentiableAt_of_local_left_inverse_hasDerivAt_zero
      (by rw [b.left_inv hu]; exact d : HasDerivAt b (0 : ℂ) (b.symm (b u)))
      (b.eventually_right_inverse bu) hi.differentiableAt
  exact ⟨ha, nn, ha.differentiableAt.conformalAt nn⟩

/-- At the vertex itself neither outer derivative is required to be nonzero.
The regular lifts on a punctured chart suffice. -/
theorem lift_conformal_at_vertex (b : OpenPartialHomeomorph ℂ ℂ) {u : ℂ}
    (hu : u ∈ b.source) {R S : ℂ → ℂ}
    (eq : R ∘ b =ᶠ[𝓝 u] S)
    (reg : ∀ᶠ z in 𝓝[≠] u, ∃ r s : ℂ, HasDerivAt R r (b z) ∧ r ≠ 0 ∧
        HasDerivAt S s z ∧ s ≠ 0) :
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  apply conformal_at_vertex b hu
  filter_upwards [reg, eventually_nhdsWithin_of_eventually_nhds eq.eventuallyEq_nhds,
    eventually_nhdsWithin_of_eventually_nhds (b.open_source.eventually_mem hu)]
    with z hz he ht
  obtain ⟨r,s,hr,nr,hs,ns⟩ := hz
  obtain ⟨hd,hn,_⟩ := regular_conformal (b.continuousAt ht) hr nr hs ns he
  exact ⟨hd.differentiableAt,hn⟩

end PolygonLift

#print axioms PolygonLift.lift_conformal_at_vertex

#print axioms PolygonLift.conformal_at_vertex

#print axioms PolygonLift.regular_conformal
