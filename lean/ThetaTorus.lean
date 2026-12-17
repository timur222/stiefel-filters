module
public import EllipticSeparation
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The two-sheeted elliptic cell on the quotient by its period lattice.
The involution has four fixed classes, indexed by two independent parities. -/
@[expose] public section
open Complex Set
noncomputable section
namespace PolygonLift.Theta

def lattice (τ : ℂ) : AddSubgroup ℂ where
  carrier := {z | InLattice τ z}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨m,n,rfl⟩ ⟨j,k,rfl⟩
    exact ⟨m+j,n+k,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨m,n,rfl⟩
    exact ⟨-m,-n,by push_cast; ring⟩

abbrev EllipticTorus (τ : ℂ) := ℂ ⧸ lattice τ

def torClass (τ : ℂ) : ℂ →+ EllipticTorus τ := QuotientAddGroup.mk' (lattice τ)

def torRep (τ : ℂ) (z : EllipticTorus τ) : ℂ :=
  (QuotientAddGroup.mk'_surjective (lattice τ) z).choose

@[simp] theorem torClass_rep (τ : ℂ) (z : EllipticTorus τ) :
    torClass τ (torRep τ z) = z :=
  (QuotientAddGroup.mk'_surjective (lattice τ) z).choose_spec

theorem torClass_eq (τ z w : ℂ) :
    torClass τ z = torClass τ w ↔ InLattice τ (z-w) := by
  rw [eq_comm,torClass,QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_,⟨m,n,rfl⟩,rfl⟩
    exact ⟨m,n,by ring⟩
  · rintro ⟨m,n,e⟩
    exact ⟨_,⟨m,n,rfl⟩,by linear_combination -e⟩

def torCell (τ s : ℂ) (z : EllipticTorus τ) : SphereC := cell τ s (torRep τ z)

@[simp] theorem torCell_class (τ s z : ℂ) :
    torCell τ s (torClass τ z) = cell τ s z :=
  related_cell s (Or.inl ((torClass_eq τ _ _).mp (torClass_rep τ _)))

variable {τ s a b : ℂ}

def mate (z : EllipticTorus τ) := torClass τ (1/2) - z

@[simp] theorem mate_mate (z : EllipticTorus τ) : mate (mate z) = z := by
  unfold mate
  abel

theorem mate_class (τ z : ℂ) : mate (torClass τ z) = torClass τ (1/2-z) := by
  rw [mate,map_sub]

theorem torCell_surjective (ht : 0 < τ.im) (hs : s ≠ 0) :
    Function.Surjective (torCell τ s) := by
  intro x
  obtain ⟨z,hz⟩ := (cell_global ht hs).2.1 x
  exact ⟨torClass τ z,by rwa [torCell_class]⟩

theorem torCell_fibre (ht : 0 < τ.im) (hs : s ≠ 0) (z w : EllipticTorus τ) :
    torCell τ s z = torCell τ s w ↔ z = w ∨ z = mate w := by
  rw [← torClass_rep τ z,← torClass_rep τ w,torCell_class,torCell_class,
    cell_fibre ht hs,← related_iff,Related,mate_class,torClass_eq,torClass_eq]
  rw [show torRep τ z - (1/2 - torRep τ w) = torRep τ z + torRep τ w - 1/2 by ring]

@[simp] theorem torCell_mate (s : ℂ) (z : EllipticTorus τ) :
    torCell τ s (mate z) = torCell τ s z := by
  rw [←torClass_rep τ z,mate_class,torCell_class,torCell_class,cell_reflect]

theorem mate_class_fixed_iff (τ z : ℂ) :
    mate (torClass τ z) = torClass τ z ↔ ∃ m n : ℤ, 2*z = 1/2 + m + τ*n := by
  rw [mate_class,eq_comm,torClass_eq]
  constructor
  · rintro ⟨m,n,e⟩
    exact ⟨m,n,by linear_combination e⟩
  · rintro ⟨m,n,e⟩
    exact ⟨m,n,by linear_combination e⟩

theorem mate_fixed_iff (z : EllipticTorus τ) :
    mate z = z ↔ ∃ m n : ℤ, 2 * torRep τ z = 1/2 + m + τ*n := by
  simpa only [torClass_rep] using mate_class_fixed_iff τ (torRep τ z)

private theorem fixed_classes {z : EllipticTorus τ} (h : mate z = z) :
    z = torClass τ (1/4) ∨ z = torClass τ (-1/4) ∨
    z = torClass τ (1/4+τ/2) ∨ z = torClass τ (-1/4+τ/2) := by
  obtain ⟨m,n,e⟩ := (mate_fixed_iff z).mp h
  obtain ⟨j,hj⟩ : ∃ j : ℤ, m = 2*j ∨ m = 2*j-1 := ⟨(m+1)/2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : ℤ, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
  have eq (w : ℂ) (hw : torRep τ z - w = j + τ*k) : z = torClass τ w :=
    (torClass_rep τ z).symm.trans ((torClass_eq τ _ _).mpr ⟨j,k,hw⟩)
  rcases hk with rfl|rfl <;> rcases hj with rfl|rfl <;> push_cast at e
  · exact Or.inl (eq _ (by linear_combination e / 2))
  · exact Or.inr (Or.inl (eq _ (by linear_combination e / 2)))
  · exact Or.inr (Or.inr (Or.inl (eq _ (by linear_combination e / 2))))
  · exact Or.inr (Or.inr (Or.inr (eq _ (by linear_combination e / 2))))

/-- The four evaluations in the order used for the normalized cell. -/
structure Corners (τ s a b : ℂ) : Prop where
  pos : cell τ s (1/4) = ↑a
  neg : cell τ s (-1/4) = ↑(-a)
  outerPos : cell τ s (1/4+τ/2) = ↑b
  outerNeg : cell τ s (-1/4+τ/2) = ↑(-b)

theorem mate_fixed_iff_corner (ht : 0 < τ.im) (hs : s ≠ 0)
    (C : Corners τ s a b) (z : EllipticTorus τ) :
    mate z = z ↔ ∃ t ∈ ({-a,a,-b,b} : Set ℂ), torCell τ s z = ↑t := by
  constructor
  · intro h
    rcases fixed_classes h with rfl|rfl|rfl|rfl
    · exact ⟨a,by simp, by rw [torCell_class,C.pos]⟩
    · exact ⟨-a,by simp, by rw [torCell_class,C.neg]⟩
    · exact ⟨b,by simp, by rw [torCell_class,C.outerPos]⟩
    · exact ⟨-b,by simp, by rw [torCell_class,C.outerNeg]⟩
  · have aux (w : ℂ) (m n : ℤ) (e : 2*w = 1/2 + m + τ*n)
        (eq : torCell τ s z = cell τ s w) : mate z = z := by
      have fixed := (mate_class_fixed_iff τ w).mpr ⟨m,n,e⟩
      rw [←torCell_class τ s w,torCell_fibre ht hs,fixed,or_self] at eq
      rwa [eq]
    rintro ⟨t,ht',he⟩
    simp only [mem_insert_iff,mem_singleton_iff] at ht'
    rcases ht' with rfl|rfl|rfl|rfl
    · exact aux (-1/4) (-1) 0 (by norm_num) (he.trans C.neg.symm)
    · exact aux (1/4) 0 0 (by norm_num) (he.trans C.pos.symm)
    · exact aux (-1/4+τ/2) (-1) 1 (by push_cast; ring) (he.trans C.outerNeg.symm)
    · exact aux (1/4+τ/2) 0 1 (by push_cast; ring) (he.trans C.outerPos.symm)

end PolygonLift.Theta
#print axioms PolygonLift.Theta.torCell_surjective
#print axioms PolygonLift.Theta.torCell_fibre
#print axioms PolygonLift.Theta.mate_fixed_iff
#print axioms PolygonLift.Theta.mate_fixed_iff_corner
