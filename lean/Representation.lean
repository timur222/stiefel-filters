module
public import SquareSphere
public import SquareCut
public import SeamIntervals
public import RectangleCharts

/-! Reconstruction for every real fraction of positive degree. Two versions:
* an explicit topological model with no input parametrisation,
* straight cuts for any prescribed initial rectangle map.
-/
@[expose] public section
open Set Topology
noncomputable section
namespace PolygonLift.RealFraction

/-- A concrete model, continuous but not conformal in the square coordinates. -/
def elementary : HalfTile := ⟨squareSphere,square_upper,square_single,square_total⟩

namespace HalfTile
variable (H : HalfTile) (F : RealFraction)

/-- One cut suffices as the geometric primitive for the connected model. -/
theorem connected_tile (H : HalfTile) : Nonempty (Tile F ModelSq) := by
  let _ := model_simply
  let _ := model_locally
  have hd : Dense (H.S '' modelInt ∪ sphereConj '' (H.S '' modelInt)) := by
    let B := H.S '' modelInt ∪ sphereConj '' (H.S '' modelInt)
    intro x
    obtain ⟨u,h⟩ := H.total x
    rcases h with rfl|rfl
    · exact closure_minimal (s := modelInt) (t := H.S ⁻¹' closure B)
        (fun z hz => subset_closure (Or.inl ⟨z,hz,rfl⟩))
        (isClosed_closure.preimage H.S.continuous) (model_dense u)
    · exact closure_minimal (s := modelInt) (t := (sphereConj ∘ H.S) ⁻¹' closure B)
        (fun z hz => subset_closure (Or.inr ⟨_,⟨z,hz,rfl⟩,rfl⟩))
        (isClosed_closure.preimage (sphereConj.continuous.comp H.S.continuous)) (model_dense u)
  exact F.exists_tile H.S (Classical.choice model_nonempty) model_dense H.upper H.single
    hd model_traces squareCut

/-- A glued pair must have exactly the same coordinates in the original
rectangle when its map is injective up to and including the boundary. -/
theorem same_coordinates (G : Grid (H.cuts F)) (hin : Function.Injective H.S)
    (p q : Fin F.degree × (G.ι × ModelSq))
    (h : (H.columns F G).project p = (H.columns F G).project q) :
    G.flatten p.2 = G.flatten q.2 := by
  let A := H.columns F G
  let up := fun x : SphereC => if 0 ≤ sphereHeight x then x else sphereConj x
  have recover (r : Fin F.degree × (G.ι × ModelSq)) :
      up (A.value r) = H.S (G.flatten r.2) := by
    let t := H.S (G.flatten r.2)
    have ht : 0 ≤ sphereHeight t := closure_minimal (s := modelInt)
      (fun z hz => (H.upper z hz).le)
      (isClosed_le continuous_const (sphereHeight.continuous.comp H.S.continuous))
      (model_dense (G.flatten r.2))
    unfold Atlas.value
    split
    · exact ite_eq_left ht
    · change up (sphereConj t) = t
      unfold up
      rw [sphereHeight_neg,sphereConj_inv]
      split
      · exact sphereConj_fixed t (le_antisymm (neg_nonneg.mp ‹_›) ht)
      · rfl
  apply hin
  rw [← recover, ← recover, ← A.on_tile, ← A.on_tile]
  exact congrArg (fun z : A.Half => up (A.R z.val)) h

end HalfTile

/-- Properties of the quotient map and the value descended from the tiles.
Compatibility quantifies over arbitrary open coordinates with meromorphic L. -/
structure Presents (F : RealFraction) {Y : Type} [TopologicalSpace Y]
    (X : Y ≃ₜ ClosedHalf) (L : Y → SphereC) : Prop where
  continuous : Continuous L
  closed_formula : ∀ x : ClosedHalf, F.R x.val = L (X.symm x)
  target : (surfaceChart X).target = {z | 0 < z.im}
  formula : ∀ z : ℂ, 0 < z.im → F.R (↑z) = L ((surfaceChart X).symm z)
  meromorphic : ∀ z : ℂ, 0 < z.im →
    MeromorphicAt (planeChart ∘ L ∘ (surfaceChart X).symm) z
  compatible : ∀ (e : OpenPartialHomeomorph Y ℂ) (u : ℂ), u ∈ e.target →
    e.symm u ∈ (surfaceChart X).source → MeromorphicAt (planeChart ∘ L ∘ e.symm) u →
    let b := e.symm.trans (surfaceChart X)
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u

theorem presents_of_eq (F : RealFraction) {Y : Type} [TopologicalSpace Y]
    (X : Y ≃ₜ ClosedHalf) (L : Y → SphereC) (eq : ∀ y, L y = F.R (X y).val) :
    F.Presents X L := by
  refine ⟨?_, ?_, chart_target X, ?_, fun _ => F.meromorphic_L X L eq,
    fun e _ => F.compatible X L eq e⟩
  · rw [funext eq]
    exact F.sphereMap.continuous.comp (continuous_subtype_val.comp X.continuous)
  · intro x
    rw [eq, X.apply_symm_apply]
  · intro z hz
    change F.R (↑z) = L (X.symm (asHalf z))
    rw [eq, X.apply_symm_apply, asHalf_val hz]

/-- Straight vertical cuts, for a prescribed initial rectangle map. -/
theorem HalfTile.representation (H : HalfTile) (F : RealFraction) :
    let A := H.columns F (H.grid F)
    F.Presents A.Xmap A.L :=
  F.presents_of_eq _ _ (H.columns F (H.grid F)).on_surface

/-- No geometric hypotheses on the input polynomials. -/
theorem polynomial_representation (P Q : Polynomial ℝ) (cop : IsCoprime P Q)
    (pos : 0 < max P.natDegree Q.natDegree) :
    let F := ofReal P Q cop pos
    let A := elementary.columns F (elementary.grid F)
    F.Presents A.Xmap A.L :=
  elementary.representation _

/-- Alternatively the quotient uses exactly d connected cut squares. -/
theorem connected_representation (F : RealFraction) :
    ∃ T : Tile F ModelSq, F.Presents T.atlas.Xmap T.atlas.L := by
  obtain ⟨T⟩ := elementary.connected_tile F
  exact ⟨T,F.presents_of_eq _ _ T.atlas.on_surface⟩

end PolygonLift.RealFraction

#print axioms PolygonLift.RealFraction.HalfTile.same_coordinates
#print axioms PolygonLift.RealFraction.HalfTile.representation
#print axioms PolygonLift.RealFraction.polynomial_representation
#print axioms PolygonLift.RealFraction.connected_representation
