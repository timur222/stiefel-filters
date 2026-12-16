module
public import StraightTiles

/-! A pair of parametrised banks with the same simple value arc has only
finitely many possible switching points. -/
@[expose] public section
open Set Topology
noncomputable section
namespace PolygonLift.RealFraction.HalfTile

private def inclusion : C(↥(Ioo (0:ℝ) 1), GridUnit) :=
  ⟨fun x => ⟨x.val,Ioo_subset_Icc_self x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem inclusion_dense : DenseRange inclusion := by
  intro t
  rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  have hi : Subtype.val '' range inclusion = Ioo (0:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact u.property
    · intro hx
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  rw [hi,closure_Ioo zero_ne_one]
  exact t.property

/-- On each closed subinterval the two banks agree throughout, or they differ
at every interior point. Isolated identifications at endpoints are allowed. -/
theorem seam_intervals (H : HalfTile) (F : RealFraction) (G : Grid (H.cuts F))
    (p q : C(GridUnit, Fin F.degree × (G.ι × ModelSq)))
    (same : ∀ t, (H.columns F G).value (p t) = (H.columns F G).value (q t))
    (inj : Function.Injective ((H.columns F G).value ∘ p)) :
    let A := H.columns F G
    ∃ B : Set ℝ, B.Finite ∧ ∃ J : Grid B, ∀ i : J.ι,
      (∀ t, A.project (p (J.map i t)) = A.project (q (J.map i t))) ∨
      (∀ t : GridUnit, t.val ∈ Ioo (0:ℝ) 1 →
        A.project (p (J.map i t)) ≠ A.project (q (J.map i t))) := by
  intro A
  let B : Set ℝ := Subtype.val '' ((A.value ∘ p) ⁻¹' F.excluded)
  have fin : B.Finite := (F.excluded_finite.preimage inj.injOn).image _
  obtain ⟨J⟩ := grid_exists B fin
  refine ⟨B,fin,J,?_⟩
  intro i
  let a := (J.map i).comp inclusion
  let P := p.comp a
  let Q := q.comp a
  have reg : RegularOver A.R (range (A.value ∘ P)) := by
    apply F.regularOver
    rintro _ ⟨t,rfl⟩ h
    exact J.avoids i (inclusion t) t.property ⟨a t,h,rfl⟩
  by_cases e : ∃ t, A.project (P t) = A.project (Q t)
  · left
    obtain ⟨t,h⟩ := e
    let _ : PreconnectedSpace ↥(Ioo (0:ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have eq := A.seam P Q (fun s => same (a s)) reg t h
    let f := A.project.comp (p.comp (J.map i))
    let g := A.project.comp (q.comp (J.map i))
    intro u
    exact closure_minimal (s := range inclusion) (t := {x | f x = g x})
      (by rintro _ ⟨v,rfl⟩; exact eq v)
      (isClosed_eq f.continuous g.continuous) (inclusion_dense u)
  · right
    exact fun t ht he => e ⟨⟨t.val,ht⟩,he⟩

end PolygonLift.RealFraction.HalfTile
#print axioms PolygonLift.RealFraction.HalfTile.seam_intervals
