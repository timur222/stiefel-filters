module
public import MarkedCover

/-! Count solutions of the finite global equations, modulo periods.
For a noncorner phase the actual sphere preimage and the prescribed
torus point determine a unique point on the normalization. -/
@[expose] public section
open Complex Set Matrix
open scoped OnePoint Classical
noncomputable section
namespace PolygonLift.Theta.Pullback

variable {F : RealFraction} {τ s a b : ℂ} {g : ℕ} {T : Period g} {α : Type}
    [DecidableEq α] [TopologicalSpace (CoverPoint F τ s a b)]
    {U : TorusMap (CoverPoint F τ s a b) T} {o : CoverPoint F τ s a b}
    {ι : CoverPoint F τ s a b → CoverPoint F τ s a b} {labels : α ↪ CoverPoint F τ s a b}
    {H : Scheme U o ι labels}
    (C : Pullback H F τ s)

/-- All solutions, with representatives of the same class identified. -/
def Solutions (w : ℂ) := {v : Jacobian T // ∃ u, C.system w u ∧ cls T u = v}

variable [CompactSpace (CoverPoint F τ s a b)] [ConnectedSpace (CoverPoint F τ s a b)]
    (hx : ∀ p, C.ρ p = p.x) (hv : ∀ p, torClass τ (C.phase.v p) = p.z)

include hx hv in
theorem solution_point {w : ℂ} {u : Vec g} (h : C.system w u) :
    ∃ p : CoverPoint F τ s a b, U.abelMap p = cls T u ∧ p.x = C.X u ∧ p.z = torClass τ w := by
  obtain ⟨p,hp⟩ := (H.tests_iff u).mp h.1
  refine ⟨p,hp,((C.maps p u hp).1.trans (hx p)).symm,?_⟩
  obtain ⟨m,n,he⟩ := C.phase.linear o H.A.base p u hp
  rw [← hv p, ← (torClass_eq τ _ _).mpr h.2, torClass_eq]
  exact ⟨m,n,by linear_combination he⟩

include hx hv in
theorem unique_class {w : ℂ} (hw : mate (torClass τ w) ≠ torClass τ w)
    {u v : Vec g} (hu : C.system w u) (hv' : C.system w v) :
    C.X u = C.X v ↔ cls T u = cls T v := by
  constructor
  · intro eq
    obtain ⟨p,hp,px,pz⟩ := C.solution_point hx hv hu
    obtain ⟨q,hq,qx,qz⟩ := C.solution_point hx hv hv'
    have h₀ (y : CoverPoint F τ s a b) (e : y.z = torClass τ w) : y.extra = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hw (by rw [← e]; exact (y.allowed h).1)
    have ep : p = q := CoverPoint.ext (px.trans (eq.trans qx.symm))
      (pz.trans qz.symm) ((h₀ p pz).trans (h₀ q qz).symm)
    exact hp.symm.trans ((congrArg U.abelMap ep).trans hq)
  · intro eq
    exact congrArg C.N.symm (H.X_lift eq)

/-- For a fixed angle off the corners this is an equivalence even over
critical values of the rational map. Only distinct solutions are counted. -/
def solutionEquiv (hx : ∀ p, C.ρ p = p.x) (hv : ∀ p, torClass τ (C.phase.v p) = p.z)
    (ht : 0 < τ.im) (hs : s ≠ 0) (w : ℂ) (hw : mate (torClass τ w) ≠ torClass τ w) :
    C.Solutions w ≃ {x : SphereC // F.R x = cell τ s w} := by
  let r (v : C.Solutions w) := v.property.choose
  have hr (v : C.Solutions w) : C.system w (r v) ∧ cls T (r v) = v.val := v.property.choose_spec
  let f (v : C.Solutions w) : {x : SphereC // F.R x = cell τ s w} :=
    ⟨C.X (r v),(C.inverse ht hs _ _).mp ⟨_,(hr v).1,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro v z he
    have eq := (C.unique_class hx hv hw (hr v).1 (hr z).1).mp (congrArg Subtype.val he)
    exact Subtype.ext ((hr v).2.symm.trans (eq.trans (hr z).2))
  · rintro ⟨x,he⟩
    obtain ⟨u,hu,hu'⟩ := (C.inverse ht hs _ _).mpr he
    let v : C.Solutions w := ⟨cls T u,u,hu,rfl⟩
    exact ⟨v,Subtype.ext (((C.unique_class hx hv hw (hr v).1 hu).mpr (hr v).2).trans hu')⟩

def enumerateSolutions (hx : ∀ p, C.ρ p = p.x) (hv : ∀ p, torClass τ (C.phase.v p) = p.z)
    (ht : 0 < τ.im) (hs : s ≠ 0) (w : ℂ) (hw : mate (torClass τ w) ≠ torClass τ w)
    (regular : cell τ s w ∉ F.excluded) :
    Fin F.degree ≃ C.Solutions w :=
  (F.enumerate _ regular).trans (C.solutionEquiv hx hv ht hs w hw).symm

end PolygonLift.Theta.Pullback
#print axioms PolygonLift.Theta.Pullback.unique_class
#print axioms PolygonLift.Theta.Pullback.enumerateSolutions
