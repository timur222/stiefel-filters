module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace PolygonLift

variable {X : Type*} [TopologicalSpace X]

/-- Every point over U has nonzero strict derivative in complex coordinates.
The charts may vary from point to point, including at infinity. -/
def RegularOver (R : X → X) (U : Set X) : Prop :=
  ∀ x, R x ∈ U → ∃ (e g : OpenPartialHomeomorph X ℂ) (a : ℂ),
    x ∈ e.source ∧ R x ∈ g.source ∧ a ≠ 0 ∧
    HasStrictDerivAt (g ∘ R ∘ e.symm) a (e x)

theorem regularCover [T2Space X] [CompactSpace X]
    {R : X → X} {U : Set X} (hc : Continuous R) (hr : RegularOver R U) :
    IsCoveringMapOn R U := by
  apply IsCoveringMapOn.of_isLocalHomeomorphOn hc
  intro x hx
  obtain ⟨e, g, a, he, hg, ha, hd⟩ := hr x hx
  have hc' : IsLocalHomeomorphOn (g ∘ R) {x} := by
    refine IsLocalHomeomorphOn.mk _ _ ?_
    rintro y (rfl : y = x)
    refine ⟨e.trans ((hd.hasStrictFDerivAt_equiv ha).toOpenPartialHomeomorph _),
      ⟨he, (hd.hasStrictFDerivAt_equiv ha).mem_toOpenPartialHomeomorph_source⟩, ?_⟩
    intro z hz
    change g (R z) = g (R (e.symm (e z)))
    rw [e.left_inv hz.1]
  have hg' : IsLocalHomeomorphOn g (R '' {x}) := by
    rintro _ ⟨y, (rfl : y = x), rfl⟩
    exact ⟨g, hg, rfl⟩
  exact (hc'.of_comp_left hg' (fun _ _ => hc.continuousAt)) x rfl

end PolygonLift

#print axioms PolygonLift.regularCover
