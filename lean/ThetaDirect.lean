module
public import ThetaSystem
public import ThetaWinding

/-! Reconstruction on a given Abel image from half-period checks.
The direct reconstruction does not use a description of the theta
divisor away from the curve. For the global system we construct all
auxiliary index sets from the available branch labels. -/
@[expose] public section
open Matrix Complex Set
noncomputable section
namespace PolygonLift.Theta
open ThetaLocus

variable {g : ℕ} {Y α : Type} [TopologicalSpace Y] [DecidableEq α] [DecidableEq Y]
    {T : Period g} {U : TorusMap Y T} {o : Y} {ι : Y → Y} {b : α ↪ Y}

namespace TorusMap
variable {i j : Y}

/-- One pair of characteristics, checked only at finitely many
half-periods and at the normalization point. -/
structure OddChart (U : TorusMap Y T) (i j o : Y) where
  S : Finset Y
  card : S.card + 1 = g
  ni : i ∉ S
  nj : j ∉ S
  a : IntVec g
  b : IntVec g
  c : IntVec g
  d : IntVec g
  num : ∀ p ∈ insert i S, U.OddAt a b p
  den : ∀ p ∈ insert j S, U.OddAt c d p
  norm₁ : character T a b (U.value o) ≠ 0
  norm₂ : character T c d (U.value o) ≠ 0

def OddChart.marking (M : U.OddChart i j o) : U.Marking i j o where
  S := M.S
  card := M.card
  ni := M.ni
  nj := M.nj
  a := M.a
  b := M.b
  c := M.c
  d := M.d
  num := by
    intro p hp
    obtain ⟨m,n,he,ho⟩ := M.num p hp
    exact odd_half_zero T U.symm _ _ _ m n he ho
  den := by
    intro p hp
    obtain ⟨m,n,he,ho⟩ := M.den p hp
    exact odd_half_zero T U.symm _ _ _ m n he ho
  norm₁ := M.norm₁
  norm₂ := M.norm₂

/-- Two disjoint half-period checks recover the homogeneous coordinate
at every lift, including common zeros of the first pair and poles.
No vanishing theorem or degree bound is assumed. -/
theorem OddChart.evaluate [CompactSpace Y] [ConnectedSpace Y]
    (M N : U.OddChart i j o) (disj : Disjoint M.S N.S)
    (X : U.Coordinate i j) (ne : i ≠ j) (norm : X.X o = -X.Z o)
    (cuts : ∀ a b, (∃ p, character T a b (U.value p) ≠ 0) →
      Nonempty (U.DiskCut a b)) (y : Y) {v : Vec g} (hv : U.abelMap y = cls T v) :
    readPair T M.marking.pair N.marking.pair v = fraction (X.X y) (X.Z y) := by
  obtain ⟨m,n,rfl⟩ := (cls_eq T (U.value y) v).mp hv
  rw [readPair_shift T U.symm]
  exact M.marking.two_charts N.marking disj X (U.degree_of_disk_cuts cuts) ne norm y

end TorusMap

namespace Scheme

/-- Auxiliary labels for two coordinate charts and the global Abel test. -/
structure Selection (g : ℕ) (i j : α) where
  S : Finset α
  D : Finset α
  sizeS : S.card + 1 = g
  sizeD : D.card + 1 = g
  iS : i ∉ S
  jS : j ∉ S
  iD : i ∉ D
  jD : j ∉ D
  disj : Disjoint S D
  B : List α
  C : List α
  c : α
  blocks : g ≠ 1 → B.Nodup ∧ C.Nodup ∧ B.length + 2 = g ∧ C.length + 2 = g ∧
    Disjoint B.toFinset C.toFinset ∧ c ∉ B ∧ c ∉ C

variable [Fintype α]

/-- From the 2g+1 branch labels other than o remove the two designated
labels, then choose g-1 twice without replacement. Shorten both sets
to g-2 for the global tests and take i as the extra label. -/
theorem selection_exists (h : Fintype.card α = 2*g+1) (i j : α) (ne : i ≠ j) :
    Nonempty (Selection g i j) := by
  let R : Finset α := Finset.univ \ {i,j}
  have pair : ({i,j} : Finset α).card = 2 := Finset.card_pair ne
  have sub : ({i,j} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have ge := Finset.card_le_card sub
  rw [pair, Finset.card_univ,h] at ge
  have size : R.card = 2*g+1-2 := by
    unfold R
    rw [Finset.card_sdiff_of_subset sub,Finset.card_univ,pair,h]
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq
    (show g-1 ≤ R.card by omega)
  have size' : (R \ S).card = R.card - S.card := Finset.card_sdiff_of_subset hS
  obtain ⟨D,hD,cD⟩ := Finset.exists_subset_card_eq
    (show g-1 ≤ (R \ S).card by omega)
  have hD' : D ⊆ R := hD.trans Finset.sdiff_subset
  have hi : i ∉ R := by simp [R]
  have hj : j ∉ R := by simp [R]
  have disj : Disjoint S D := Finset.disjoint_left.mpr
    fun _ hs hd => (Finset.mem_sdiff.mp (hD hd)).2 hs
  obtain ⟨B,hB,cB⟩ := Finset.exists_subset_card_eq (show g-2 ≤ S.card by omega)
  obtain ⟨C,hC,cC⟩ := Finset.exists_subset_card_eq (show g-2 ≤ D.card by omega)
  refine ⟨⟨S,D,by omega,by omega,fun he => hi (hS he),fun he => hj (hS he),
    fun he => hi (hD' he),fun he => hj (hD' he),disj,B.toList,C.toList,i,?_⟩⟩
  intro hg
  have iB : i ∉ B := fun he => hi (hS (hB he))
  have iC : i ∉ C := fun he => hi (hD' (hC he))
  have bc : Disjoint B C := disj.mono hB hC
  simp [Finset.nodup_toList,cB,cC,bc,iB,iC,show g-2+2 = g by omega]

/-- Only the branch data, the global vanishing statement, the number
of labels and the chosen distinct pair are needed to define a scheme. -/
def of_labels (A : AbelData g U.abelMap o ι b) (V : U.Vanishing)
    (h : Fintype.card α = 2*g+1) (i j : α) (ne : i ≠ j) : Scheme U o ι b :=
  let W := Classical.choice (selection_exists h i j ne)
  { A := A, V := V, i := i, j := j, ne := ne
    S := W.S, D := W.D, sizeS := W.sizeS, sizeD := W.sizeD
    iS := W.iS, jS := W.jS, iD := W.iD, jD := W.jD, disj := W.disj
    B := W.B, C := W.C, c := W.c, blocks := W.blocks }

end Scheme

end PolygonLift.Theta
#print axioms PolygonLift.Theta.TorusMap.OddChart.evaluate
#print axioms PolygonLift.Theta.Scheme.selection_exists
#print axioms PolygonLift.Theta.Scheme.of_labels
