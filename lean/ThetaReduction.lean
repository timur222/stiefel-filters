module
public import ThetaLocus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Find

/-! # The Abel curve as a finite intersection of theta translates

The geometric input is separated from the finite argument. For a pointed
hyperelliptic curve one needs existence of representatives of degree at most
the genus, uniqueness for a reduced divisor of degree equal to the genus,
and Riemann vanishing. In particular we do not assume any characterization
of the Abel curve by theta equations.
-/

@[expose] public section
open Finset
namespace PolygonLift.ThetaLocus

variable {α Y J K : Type*} [AddCommGroup J] [Zero K]

/-- Sum of the Abel images of an effective divisor, with multiplicity. -/
def abel (u : Y → J) (D : Multiset Y) : J := (D.map u).sum

@[simp] theorem abel_zero (u : Y → J) : abel u 0 = 0 := by simp [abel]

@[simp] theorem abel_cons (u : Y → J) (p : Y) (D : Multiset Y) :
    abel u (p ::ₘ D) = u p + abel u D := by simp [abel]

/-- No base point and no pair of conjugate points. If p is fixed by the
involution, the second condition forbids a second copy of p. -/
def Reduced (o : Y) (ι : Y → Y) (D : Multiset Y) : Prop :=
  o ∉ D ∧ ∀ p R, D = p ::ₘ R → ι p ∉ R

variable {g : ℕ} {u : Y → J} {o : Y} {ι : Y → Y} {b : α ↪ Y}

theorem Reduced.tail {D : Multiset Y} {p : Y} (h : Reduced o ι (p ::ₘ D)) :
    Reduced o ι D := by
  refine ⟨fun ho => h.1 (Multiset.mem_cons.mpr (.inr ho)), ?_⟩
  rintro q R rfl hq
  exact h.2 q (p ::ₘ R) (Multiset.cons_swap _ _ _) (Multiset.mem_cons.mpr (.inr hq))

theorem Reduced.cons_fixed {D : Multiset Y} {q : Y} (h : Reduced o ι D)
    (hi : Function.Involutive ι) (hf : ι q = q) (hne : q ≠ o) (hq : q ∉ D) :
    Reduced o ι (q ::ₘ D) := by
  refine ⟨by simp [hne.symm, h.1], ?_⟩
  intro p R he hp
  rcases Multiset.cons_eq_cons.mp he with ⟨rfl,rfl⟩ | ⟨hn,T,rfl,rfl⟩
  · exact hq (hf ▸ hp)
  · rcases Multiset.mem_cons.mp hp with he | ht
    · exact hn (hi.injective (hf.trans he.symm))
    · exact h.2 p T rfl ht

/-- Abstract Abel data. The labels b are branch points other than o.
The uniqueness input compares with *every* effective divisor of degree g. -/
structure AbelData (g : ℕ) (u : Y → J) (o : Y) (ι : Y → Y) (b : α ↪ Y) : Prop where
  base : u o = 0
  invol : Function.Involutive ι
  opposite : ∀ p, u (ι p) = -u p
  fixed : ∀ i, ι (b i) = b i
  away : ∀ i, b i ≠ o
  exists_rep : ∀ v, ∃ D : Multiset Y, D.card ≤ g ∧ abel u D = v
  unique : ∀ D E : Multiset Y, D.card = g → Reduced o ι D →
    E.card = g → abel u D = abel u E → D = E

/-- Riemann's vanishing theorem, with a choice of representatives if needed.
Only the zero set is used, so the scalar target can be any type with zero. -/
def Riemann (g : ℕ) (u : Y → J) (b : α ↪ Y) (θ : Finset α → J → K) : Prop :=
  ∀ S v, θ S v = 0 ↔
    ∃ E : Multiset Y, E.card + 1 = g ∧ abel u E = v + ∑ j ∈ S, u (b j)

/-- Set of branch labels occurring in a divisor. The curve and even the
label type can be infinite. -/
noncomputable def hits (b : α ↪ Y) (D : Multiset Y) : Finset α := by
  classical
  exact D.toFinset.preimage b b.injective.injOn

@[simp] theorem mem_hits {i : α} {D : Multiset Y} : i ∈ hits b D ↔ b i ∈ D := by
  classical
  simp [hits]

theorem card_hits (b : α ↪ Y) (D : Multiset Y) : (hits b D).card ≤ D.card := by
  classical
  have sub : (hits b D).map b ⊆ D.toFinset := map_subset_iff_subset_preimage.mpr (Subset.refl _)
  simpa only [card_map] using (card_le_card sub).trans D.toFinset_card_le

namespace AbelData

variable (A : AbelData g u o ι b)
include A

theorem two_torsion (i : α) : u (b i) + u (b i) = 0 := by
  have e := A.opposite (b i)
  rw [A.fixed] at e
  exact eq_neg_iff_add_eq_zero.mp e

/-- A representative of least degree is reduced. -/
theorem reduced_rep (v : J) : ∃ D : Multiset Y,
    D.card ≤ g ∧ abel u D = v ∧ Reduced o ι D := by
  classical
  obtain ⟨E,hE,eE⟩ := A.exists_rep v
  have h : ∃ n : ℕ, ∃ D : Multiset Y, D.card = n ∧ abel u D = v :=
    ⟨E.card,E,rfl,eE⟩
  obtain ⟨D,hD,eD⟩ := Nat.find_spec h
  have le (R : Multiset Y) (e : abel u R = v) : D.card ≤ R.card := by
    rw [hD]
    exact Nat.find_min' h ⟨R,rfl,e⟩
  refine ⟨D,(le E eE).trans hE,eD,?_,?_⟩
  · intro hm
    obtain ⟨R,hr⟩ := Multiset.exists_cons_of_mem hm
    rw [hr,abel_cons,A.base,zero_add] at eD
    have := le R eD
    simp [hr] at this
    omega
  · intro p R hpr hp
    obtain ⟨T,ht⟩ := Multiset.exists_cons_of_mem hp
    rw [hpr,ht,abel_cons,abel_cons,A.opposite,← add_assoc,add_neg_cancel,zero_add] at eD
    have := le T eD
    simp [hpr,ht] at this
    omega

variable [DecidableEq α]

/-- Add one copy of each branch label of S. At a hit we delete the old
copy instead. The last conjunct records that unprocessed labels have kept
their original membership, even though the other points can have arbitrary
multiplicity. -/
theorem cancel_labels {D : Multiset Y} (hD : Reduced o ι D) (S : Finset α) :
    ∃ R : Multiset Y, Reduced o ι R ∧
      abel u R = abel u D + ∑ j ∈ S, u (b j) ∧
      D.card + S.card = R.card + 2 * (S ∩ hits b D).card ∧
      ∀ j ∉ S, b j ∈ R ↔ b j ∈ D := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,hD,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨R,hr,er,cr,mem⟩ := ih
    rw [sum_insert hi, add_left_comm (abel u D), ← er, card_insert_of_notMem hi]
    by_cases hit : i ∈ hits b D
    · obtain ⟨T,ht⟩ := Multiset.exists_cons_of_mem ((mem i hi).mpr (mem_hits.mp hit))
      subst R
      refine ⟨T,hr.tail,?_,?_,?_⟩
      · rw [abel_cons, ← add_assoc, A.two_torsion, zero_add]
      · have hn : i ∉ S ∩ hits b D := fun h => hi (mem_inter.mp h).1
        rw [insert_inter_of_mem hit,card_insert_of_notMem hn]
        rw [Multiset.card_cons] at cr
        omega
      · intro j hj
        have hji : j ≠ i := fun e => hj (mem_insert.mpr (.inl e))
        have hjs : j ∉ S := fun h => hj (mem_insert.mpr (.inr h))
        simpa [hji] using mem j hjs
    · have hnot : b i ∉ R := fun h => hit (mem_hits.mpr ((mem i hi).mp h))
      refine ⟨b i ::ₘ R, hr.cons_fixed A.invol (A.fixed i) (A.away i) hnot,
        abel_cons _ _ _,?_,?_⟩
      · rw [insert_inter_of_notMem hit,Multiset.card_cons]
        omega
      · intro j hj
        have hji : j ≠ i := fun e => hj (mem_insert.mpr (.inl e))
        have hjs : j ∉ S := fun h => hj (mem_insert.mpr (.inr h))
        simpa [hji] using mem j hjs

variable {θ : Finset α → J → K}

/-- A theta zero precludes reduced degree exactly g. Padding the competing
representative with one copy of o would violate uniqueness. -/
theorem pass_of_zero (van : Riemann g u b θ)
    {D : Multiset Y} (hD : Reduced o ι D) {S : Finset α} (hz : θ S (abel u D) = 0) :
    Pass D.card g (hits b D) S := by
  obtain ⟨R,hr,er,cr,_⟩ := A.cancel_labels hD S
  obtain ⟨E,he,ee⟩ := (van _ _).mp hz
  intro h
  have hc : R.card = g := Nat.add_right_cancel (cr.symm.trans h)
  have heq : R = o ::ₘ E :=
    A.unique _ _ hc hr (by rwa [Multiset.card_cons]) (by rw [abel_cons,A.base,zero_add,ee,er])
  exact hr.1 (heq.symm ▸ Multiset.mem_cons_self _ _)

omit [DecidableEq α] in
/-- For a point of the curve every test of size at most g-2 vanishes.
The remaining terms are copies of o. -/
theorem zero_on_curve (van : Riemann g u b θ)
    {S : Finset α} (hs : S.card + 2 ≤ g) (p : Y) : θ S (u p) = 0 := by
  apply (van _ _).mpr
  let R := Multiset.replicate (g - (S.card + 2)) o
  refine ⟨p ::ₘ (S.val.map b + R),?_,?_⟩
  · simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_map, Finset.card_val,
      R, Multiset.card_replicate]
    omega
  · rw [abel_cons]
    congr 1
    simp [abel,R,A.base,Multiset.map_map]

omit [DecidableEq α] in
theorem in_range {D : Multiset Y} (hd : D.card ≤ 1) : abel u D ∈ Set.range u := by
  rcases Nat.eq_zero_or_pos D.card with h|h
  · rw [Multiset.card_eq_zero.mp h,abel_zero]
    exact ⟨o,A.base⟩
  · obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp (show D.card = 1 by omega)
    exact ⟨p,by simp [abel]⟩

omit [DecidableEq α] in
theorem genus_one (hg : g = 1) : Function.Surjective u := by
  intro v
  obtain ⟨D,hd,rfl⟩ := A.exists_rep v
  exact A.in_range (hg ▸ hd)


/-- Distinct non-base branch points always form a reduced divisor. -/
theorem reduced_branch (S : Finset α) : Reduced o ι (S.val.map b) := by
  induction S using Finset.induction_on with
  | empty => simp [Reduced]
  | @insert i S hi ih =>
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons]
    apply ih.cons_fixed A.invol (A.fixed i) (A.away i)
    simpa using hi

/-- The restriction to the Abel curve of a translate indexed by g distinct
non-base branch labels vanishes precisely at those branch points. To test
membership we add the conjugate of p to the competing divisor, so there is
no need for a separate theta parity assumption. -/
theorem branch_zero_iff (van : Riemann g u b θ)
    {S : Finset α} (hs : S.card = g) (p : Y) :
    θ S (u p) = 0 ↔ ∃ j ∈ S, b j = p := by
  let M := S.val.map b
  have sm : abel u M = ∑ j ∈ S, u (b j) := by simp [abel,M,Multiset.map_map]
  have cm : M.card = g := by simpa [M] using hs
  rw [van]
  constructor
  · rintro ⟨E,he,ee⟩
    have eq : M = ι p ::ₘ E :=
      A.unique M _ cm (A.reduced_branch S) (by rwa [Multiset.card_cons])
        (by rw [abel_cons,A.opposite,ee,sm,← add_assoc,neg_add_cancel,zero_add])
    have hm : ι p ∈ M := eq.symm ▸ Multiset.mem_cons_self _ _
    obtain ⟨j,hj,hjp⟩ := Multiset.mem_map.mp hm
    exact ⟨j,hj,A.invol.injective ((A.fixed j).trans hjp)⟩
  · rintro ⟨j,hj,rfl⟩
    have hm : b j ∈ M := Multiset.mem_map.mpr ⟨j,hj,rfl⟩
    obtain ⟨E,he⟩ := Multiset.exists_cons_of_mem hm
    refine ⟨E,by rwa [he,Multiset.card_cons] at cm,?_⟩
    rw [← sm,he,abel_cons,← add_assoc,A.two_torsion,zero_add]

/-- At the origin, the theta constants in the quotient of §5 are nonzero. -/
theorem constant_ne_zero (van : Riemann g u b θ)
    {S : Finset α} (hs : S.card = g) : θ S 0 ≠ 0 := by
  rw [← A.base, Ne, A.branch_zero_iff van hs]
  rintro ⟨j,_,hj⟩
  exact A.away j hj

end AbelData

variable [DecidableEq α]

/-- Initial segments, one deletion and one replacement per label. -/
def blockFamily (B : List α) (c : α) : Finset (Finset α) :=
  (B.inits.map List.toFinset).toFinset ∪
    (B.toFinset.image fun j => B.toFinset.erase j) ∪
    (B.toFinset.image fun j => insert c (B.toFinset.erase j))

/-- The family from §4.1. The empty prefix occurs only once after deduplication. -/
def family (B C : List α) (c : α) := blockFamily B c ∪ blockFamily C c

theorem mem_blockFamily {S : Finset α} {B : List α} {c : α} :
    S ∈ blockFamily B c ↔
      (∃ P : List α, P <+: B ∧ P.toFinset = S) ∨
      (∃ j ∈ B.toFinset, B.toFinset.erase j = S) ∨
      (∃ j ∈ B.toFinset, insert c (B.toFinset.erase j) = S) := by
  simp only [blockFamily, mem_union, List.mem_toFinset, List.mem_map, List.mem_inits,
    mem_image, or_assoc]

theorem empty_mem_blockFamily (B : List α) (c : α) : ∅ ∈ blockFamily B c := by
  exact mem_blockFamily.mpr (.inl ⟨[],⟨B,rfl⟩,rfl⟩)

theorem blockFamily_card_le (B : List α) (c : α) :
    (blockFamily B c).card ≤ 1 + 3 * B.length := by
  have bound : (B.inits.map List.toFinset).toFinset.card ≤ B.length + 1 := by
    simpa [List.length_inits] using (B.inits.map List.toFinset).toFinset_card_le
  unfold blockFamily
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add bound (card_image_le.trans B.toFinset_card_le)))
    (card_image_le.trans B.toFinset_card_le)).trans ?_)
  omega

theorem family_card_le {B C : List α} {c : α} (hb : B.length + 2 = g)
    (hc : C.length + 2 = g) : (family B C c).card ≤ 1 + 6 * (g - 2) := by
  have pos : 0 < (blockFamily B c ∩ blockFamily C c).card :=
    card_pos.mpr ⟨∅,mem_inter.mpr ⟨empty_mem_blockFamily _ _,empty_mem_blockFamily _ _⟩⟩
  have := card_union_add_card_inter (blockFamily B c) (blockFamily C c)
  have bnd := blockFamily_card_le B c
  have cnd := blockFamily_card_le C c
  unfold family
  omega

theorem card_le_of_mem_blockFamily {B : List α} {c : α} {S : Finset α}
    (h : S ∈ blockFamily B c) : S.card ≤ B.length := by
  rcases mem_blockFamily.mp h with ⟨P,hP,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact P.toFinset_card_le.trans hP.length_le
  · exact (card_le_card (erase_subset _ _)).trans B.toFinset_card_le
  · apply (card_insert_le _ _).trans
    rw [card_erase_add_one hj]
    exact B.toFinset_card_le

/-- Turn the explicit list of prefix tests into the inductive certificate
used by the degree argument. -/
theorem prefixes_of_pass {d : ℕ} {D : Finset α} {B : List α} (hn : B.Nodup)
    (hp : ∀ P : List α, P <+: B → Pass d g D P.toFinset) :
    Prefixes d g D B.toFinset := by
  induction B using List.reverseRecOn with
  | nil => exact .start (hp [] ⟨[],rfl⟩)
  | append_singleton B i ih =>
    obtain ⟨hB,_,hbi⟩ := List.nodup_append.mp hn
    have old := ih hB fun P hP => hp P (hP.trans (List.prefix_append _ _))
    have step := hp (B ++ [i]) ⟨[],by simp⟩
    have fresh : i ∉ B.toFinset :=
      fun h => hbi i (List.mem_toFinset.mp h) i (by simp) rfl
    have e : (B ++ [i]).toFinset = insert i B.toFinset := by
      ext j
      simp
    rw [e] at step ⊢
    exact .step old fresh step

theorem block_of_pass {d : ℕ} {D : Finset α} {B : List α} {c : α}
    (hn : B.Nodup) (hs : B.length + 2 = g) (hf : c ∉ B)
    (hp : ∀ S ∈ blockFamily B c, Pass d g D S) : Block d g D B.toFinset c := by
  refine ⟨by rwa [List.toFinset_card_of_nodup hn],by simpa using hf,?_,?_,?_⟩
  · exact prefixes_of_pass hn fun P hP => hp _ (mem_blockFamily.mpr (.inl ⟨P,hP,rfl⟩))
  · exact fun j hj => hp _ (mem_blockFamily.mpr (.inr (.inl ⟨j,hj,rfl⟩)))
  · exact fun j hj => hp _ (mem_blockFamily.mpr (.inr (.inr ⟨j,hj,rfl⟩)))

/-- Global test for the image of the Abel map. The two ordered blocks have
size g-2, are disjoint, and omit the extra label c. -/
theorem AbelData.global_criterion (A : AbelData g u o ι b)
    {θ : Finset α → J → K} (van : Riemann g u b θ)
    {B C : List α} {c : α} (nB : B.Nodup) (nC : C.Nodup)
    (sB : B.length + 2 = g) (sC : C.length + 2 = g)
    (dj : Disjoint B.toFinset C.toFinset) (fB : c ∉ B) (fC : c ∉ C) (v : J) :
    (∀ S ∈ family B C c, θ S v = 0) ↔ v ∈ Set.range u := by
  constructor
  · intro tests
    obtain ⟨D,hd,rfl,hr⟩ := A.reduced_rep v
    have pass (S) (hs : S ∈ family B C c) :=
      A.pass_of_zero van hr (tests S hs)
    have hB := block_of_pass nB sB fB fun S hs => pass S (mem_union.mpr (.inl hs))
    have hC := block_of_pass nC sC fC fun S hs => pass S (mem_union.mpr (.inr hs))
    exact A.in_range (degree_le_one hd (card_hits b D) dj hB hC)
  · rintro ⟨p,rfl⟩ S hs
    apply A.zero_on_curve van _ p
    rcases mem_union.mp hs with h|h
    · have := card_le_of_mem_blockFamily h
      omega
    · have := card_le_of_mem_blockFamily h
      omega

end PolygonLift.ThetaLocus
#print axioms PolygonLift.ThetaLocus.AbelData.global_criterion
#print axioms PolygonLift.ThetaLocus.family_card_le

#print axioms PolygonLift.ThetaLocus.AbelData.branch_zero_iff
