module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Filter Topology
namespace PolygonLift

theorem corner_obstruction {R S W : ℂ → ℂ} {z t r : ℂ}
    (hval : R z = t) (hR : HasDerivAt R r z) (hr : r ≠ 0)
    (hS : ∀ u, S u = t → HasDerivAt S 0 u)
    (hW : DifferentiableAt ℂ W z)
    (he : R =ᶠ[𝓝 z] S ∘ W) : False := by
  have hs := hS (W z) (he.eq_of_nhds.symm.trans hval)
  have he' := (hs.comp z hW.hasDerivAt).congr_of_eventuallyEq he
  exact hr (by simpa using hR.unique he')

end PolygonLift
#print axioms PolygonLift.corner_obstruction
