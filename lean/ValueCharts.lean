module
public import RationalTiles
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-! When a coordinate makes the descended function meromorphic, its
transition to the source coordinate is automatically biholomorphic.
No choice of branching orders, including at a pole, is required. -/
@[expose] public section
open Set Topology Filter
open scoped OnePoint
noncomputable section
namespace PolygonLift
namespace RealFraction
variable (F : RealFraction)

/-- A finite exceptional set in the source, including all finite poles. -/
theorem punctured_regular (x : ℂ) :
    ∀ᶠ z : ℂ in 𝓝[≠] x, F.R (↑z) ∉ F.excluded := by
  let B : Set ℂ := {z | F.R (↑z) ∈ F.excluded}
  have fin : B.Finite := by
    have h := F.excluded_finite.biUnion (fun t _ => F.finite_fibre t)
    apply (h.preimage (OnePoint.coe_injective (X := ℂ)).injOn).subset
    exact fun z hz => mem_biUnion hz (show F.R (↑z) = F.R (↑z) from rfl)
  have hc := (fin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
    (show x ∈ (B \ {x})ᶜ by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with z hne hz
  exact fun h => hz ⟨h,hne⟩

def planar (z : ℂ) := planeChart (F.R (↑z))

theorem Q_ne {z : ℂ} (h : F.R (↑z) ∉ F.excluded) : F.Q.eval z ≠ 0 := by
  intro hz
  exact h (Or.inl (by simp [R,evalSphere,fraction,hz]))

theorem planar_eq {z : ℂ} (h : F.Q.eval z ≠ 0) :
    F.planar z = F.P.eval z / F.Q.eval z := by
  change planeChart (fraction _ _) = _
  rw [fraction_of_ne h, planeChart_coe]

theorem planar_meromorphic (x : ℂ) : MeromorphicAt F.planar x := by
  apply ((polyAnalytic F.P x).meromorphicAt.div (polyAnalytic F.Q x).meromorphicAt).congr
  exact (F.punctured_regular x).mono fun _ hz => (F.planar_eq (F.Q_ne hz)).symm

theorem regular_derivative {z : ℂ} (h : F.R (↑z) ∉ F.excluded) :
    ∃ r : ℂ, HasDerivAt F.planar r z ∧ r ≠ 0 := by
  have hn := F.Q_ne h
  refine ⟨_, ?_, div_ne_zero (F.regular_point h) (pow_ne_zero 2 hn)⟩
  apply ((F.P.hasDerivAt z).div (F.Q.hasDerivAt z) hn).congr_of_eventuallyEq
  filter_upwards [(polyAnalytic F.Q z).continuousAt.eventually_ne hn] with w hw
  exact F.planar_eq hw

end RealFraction

/-- An analytic topological coordinate cannot have a critical point. -/
theorem chart_conformal (b : OpenPartialHomeomorph ℂ ℂ) {u : ℂ}
    (hu : u ∈ b.source) (ha : AnalyticAt ℂ b u) :
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  apply conformal_at_vertex b hu
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with he|he
  · have h : ∀ᶠ z in 𝓝 u, z ∈ b.source ∧ AnalyticAt ℂ b z ∧ deriv b z = 0 :=
      (b.open_source.eventually_mem hu).and (ha.eventually_analyticAt.and he)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨z,hz,hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds u hr)).and (self_mem_nhdsWithin (s := {u}ᶜ))).exists
    have eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u r).isPreconnected
      (f := ⇑b) (fun w hw => (hsub hw).2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (hsub hw).2.2) hz (Metric.mem_ball_self hr)
    exact (hne (b.injOn (hsub hz).1 hu eq)).elim
  · filter_upwards [he, eventually_nhdsWithin_of_eventually_nhds ha.eventually_analyticAt]
      with z hn hz
    exact ⟨hz.differentiableAt,hn⟩

namespace RealFraction
variable (F : RealFraction)

/-- No regularity of b other than being a local homeomorphism is assumed. -/
theorem transition (b : OpenPartialHomeomorph ℂ ℂ) {u : ℂ} (hu : u ∈ b.source)
    (hm : MeromorphicAt (F.planar ∘ b) u) :
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  have t : Tendsto b (𝓝[≠] u) (𝓝[≠] b u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(b.continuousAt hu).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (b.open_source.eventually_mem hu)]
      with z hz hs
    exact fun e => hz (b.injOn hs hu e)
  apply chart_conformal b hu
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ (b.continuousAt hu)
  filter_upwards [hm.eventually_analyticAt, t.eventually (F.punctured_regular _),
    eventually_nhdsWithin_of_eventually_nhds (b.open_source.eventually_mem hu)] with z hz he hs
  obtain ⟨r,hd,hn⟩ := F.regular_derivative he
  exact (HasDerivAt.of_comp_left (b.continuousAt hs) hd hz.differentiableAt.hasDerivAt
    hn Filter.EventuallyEq.rfl).differentiableAt

end RealFraction
end PolygonLift

#print axioms PolygonLift.RealFraction.planar_meromorphic
#print axioms PolygonLift.RealFraction.transition
