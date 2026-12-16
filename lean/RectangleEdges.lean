module
public import EuclideanRectangle

/-! Pairwise gluing along sides of columns, in the coordinates of the
original closed rectangle. The value-matching hypothesis of seam_intervals
is derived here, including the case of opposite orientations. -/
@[expose] public section
open Set
noncomputable section
namespace PolygonLift.RealFraction.RectangleMap

variable (M : RectangleMap) (F : RealFraction) (G : Grid (M.toHalfTile.cuts F))

def bank (i : G.ι) (k : Fin F.degree) (p : C(GridUnit,ModelSq)) :
    C(GridUnit, Fin F.degree × (G.ι × ModelSq)) :=
  ⟨fun t => (k,i,p t), continuous_const.prodMk (continuous_const.prodMk p.continuous)⟩

/-- Two banks have been parametrised by the same simple arc in the uncut
rectangle. It lies on the outer boundary, or its open part lies inside.
Only finitely many parameter intervals and isolated endpoints can be glued. -/
theorem edge_decomposition (i j : G.ι) (k l : Fin F.degree) (p q : C(GridUnit,ModelSq))
    (coord : ∀ t, G.col i (p t) = G.col j (q t))
    (simple : Function.Injective (G.col i ∘ p))
    (location : (∀ t, G.col i (p t) ∉ modelInt) ∨
      ∀ t : GridUnit, t.val ∈ Ioo (0:ℝ) 1 → G.col i (p t) ∈ modelInt) :
    let A := M.toHalfTile.columns F G
    let P := M.bank F G i k p
    let Q := M.bank F G j l q
    ∃ B : Set ℝ, B.Finite ∧ ∃ J : Grid B, ∀ h : J.ι,
      (∀ t, A.project (P (J.map h t)) = A.project (Q (J.map h t))) ∨
      (∀ t : GridUnit, t.val ∈ Ioo (0:ℝ) 1 →
        A.project (P (J.map h t)) ≠ A.project (Q (J.map h t))) := by
  intro A P Q
  let v := fun t => M.S (G.col i (p t))
  let a := 0 ≤ sphereHeight (A.branch k (i,(Classical.choice model_nonempty).val))
  let b := 0 ≤ sphereHeight (A.branch l (j,(Classical.choice model_nonempty).val))
  let _ : Decidable a := inferInstanceAs (Decidable (0 ≤ sphereHeight _))
  let _ : Decidable b := inferInstanceAs (Decidable (0 ≤ sphereHeight _))
  have ep (t) : A.value (P t) = (if a then v t else sphereConj (v t)) := rfl
  have eq (t) : A.value (Q t) = (if b then v t else sphereConj (v t)) := by
    change (if b then M.S (G.col j (q t)) else sphereConj (M.S (G.col j (q t)))) = _
    rw [← coord]
  have inj : Function.Injective (A.value ∘ P) := by
    intro t u e
    change A.value (P t) = A.value (P u) at e
    rw [ep,ep] at e
    apply simple
    apply M.injective
    split at e
    · exact e
    · have h := congrArg sphereConj e
      rwa [sphereConj_inv,sphereConj_inv] at h
  by_cases same : ∀ t, A.value (P t) = A.value (Q t)
  · exact M.toHalfTile.seam_intervals F G P Q same inj
  have diff : ¬ (a ↔ b) := by
    intro e
    apply same
    intro t
    rw [ep,eq]
    simp only [e]
  have loc := location.resolve_left (by
    intro out
    apply same
    intro t
    have h : sphereConj (v t) = v t := sphereConj_fixed _ (M.boundary _ (out t))
    rw [ep,eq,h,ite_self,ite_self])
  obtain ⟨J⟩ := grid_exists ∅ finite_empty
  refine ⟨∅,finite_empty,J,fun h => Or.inr ?_⟩
  intro t ht e
  have hu : (J.map h t).val ∈ Ioo (0:ℝ) 1 :=
    (J.col_int h (x := (t,t)) ⟨ht,ht⟩).1
  have pos : 0 < sphereHeight (v (J.map h t)) := M.upper _ (loc _ hu)
  have he : A.value (P (J.map h t)) = A.value (Q (J.map h t)) := by
    rw [← A.on_tile, ← A.on_tile,e]
  rw [ep,eq] at he
  have neg := congrArg sphereHeight he
  by_cases ha : a <;> by_cases hb : b
  · exact diff (iff_of_true ha hb)
  · simp only [ha,hb,ite_true,ite_false,sphereHeight_neg] at neg
    linarith
  · simp only [ha,hb,ite_true,ite_false,sphereHeight_neg] at neg
    linarith
  · exact diff (iff_of_false ha hb)

end PolygonLift.RealFraction.RectangleMap
#print axioms PolygonLift.RealFraction.RectangleMap.edge_decomposition
