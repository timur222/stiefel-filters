module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Lemmas

/-! The finite combinatorial step in the theta criterion for the Abel curve.
D records the branch labels present in a reduced divisor of degree d.
Other points in the divisor are permitted, so D.card can be smaller than d.
The geometric input from Riemann vanishing is that a tested translate
cannot leave degree g after cancellation of conjugate pairs. -/

@[expose] public section
open Finset
namespace PolygonLift.ThetaLocus

variable {α : Type*} [DecidableEq α]

/-- Written without subtraction to avoid truncating natural numbers. -/
def Pass (d g : ℕ) (D S : Finset α) : Prop :=
  d + S.card ≠ g + 2 * (S ∩ D).card

/-- All prefixes, including the empty one, pass along one ordering of B. -/
inductive Prefixes (d g : ℕ) (D : Finset α) : Finset α → Prop
  | start : Pass d g D ∅ → Prefixes d g D ∅
  | step {S : Finset α} {x : α} : Prefixes d g D S → x ∉ S →
      Pass d g D (insert x S) → Prefixes d g D (insert x S)

/-- Tests on one block, including deletion and replacement by c. -/
structure Block (d g : ℕ) (D B : Finset α) (c : α) : Prop where
  size : B.card + 2 = g
  fresh : c ∉ B
  chain : Prefixes d g D B
  deletion : ∀ a ∈ B, Pass d g D (B.erase a)
  replacement : ∀ a ∈ B, Pass d g D (insert c (B.erase a))

variable {d g : ℕ} {D B C : Finset α} {c : α}

theorem Prefixes.bound (h : Prefixes d g D B) (hd : d ≤ g) :
    d + B.card < g + 2 * (B ∩ D).card := by
  induction h with
  | start h =>
    simp [Pass] at h
    simpa using lt_of_le_of_ne hd h
  | @step S x _ hx test ih =>
    have inc : (S ∩ D).card ≤ (insert x S ∩ D).card :=
      card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl D))
    unfold Pass at test
    rw [card_insert_of_notMem hx] at test ⊢
    omega

/-- Deletion forces twice the hit count to be at least d.
Replacement makes that bound strict unless c is itself a hit. -/
theorem Block.hits (h : Block d g D B c) (hd : d ≤ g) (ht : 2 ≤ d) :
    d ≤ 2 * (B ∩ D).card ∧ (c ∉ D → d < 2 * (B ∩ D).card) := by
  have b := h.chain.bound hd
  have s := h.size
  have pos : 0 < (B ∩ D).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have haB := (mem_inter.mp ha).1
  have bpos := card_pos.mpr (show B.Nonempty from ⟨a,haB⟩)
  have del := h.deletion a haB
  unfold Pass at del
  rw [card_erase_of_mem haB,erase_inter,card_erase_of_mem ha] at del
  refine ⟨by omega, ?_⟩
  intro hc
  have rep := h.replacement a haB
  have fresh : c ∉ B.erase a := fun e => h.fresh (mem_of_mem_erase e)
  unfold Pass at rep
  rw [card_insert_of_notMem fresh,card_erase_of_mem haB,insert_inter_of_notMem hc,
    erase_inter,card_erase_of_mem ha] at rep
  omega

/-- Two disjoint tested blocks rule out all reduced degrees from 2 to g. -/
theorem degree_le_one (hd : d ≤ g) (hD : D.card ≤ d) (disj : Disjoint B C)
    (hB : Block d g D B c) (hC : Block d g D C c) : d ≤ 1 := by
  by_contra! h
  have ⟨u,u'⟩ := hB.hits hd h
  have ⟨v,v'⟩ := hC.hits hd h
  have dj : Disjoint (B ∩ D) (C ∩ D) :=
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left disj)
  have sub : (B ∩ D) ∪ (C ∩ D) ⊆ D := union_subset inter_subset_right inter_subset_right
  by_cases hc : c ∈ D
  · have hn : c ∉ (B ∩ D) ∪ (C ∩ D) := by simp [hB.fresh,hC.fresh]
    have b := card_le_card (insert_subset hc sub)
    rw [card_insert_of_notMem hn,card_union_of_disjoint dj] at b
    omega
  · have b := card_le_card sub
    rw [card_union_of_disjoint dj] at b
    specialize u' hc
    omega

end PolygonLift.ThetaLocus
#print axioms PolygonLift.ThetaLocus.degree_le_one
