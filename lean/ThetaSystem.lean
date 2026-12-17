module
public import ThetaJacobian
public import ThetaRecovery

/-! The finite list of vanishing tests and the two pairs used to
compute a coordinate. The system can be applied to an arbitrary vector,
without assuming it to be an Abel integral. -/
@[expose] public section
open Matrix Complex Set
noncomputable section
namespace PolygonLift.Theta
open ThetaLocus

variable {g : ℕ} {Y α : Type} [TopologicalSpace Y] [DecidableEq α] [DecidableEq Y]
    {T : Period g} {U : TorusMap Y T} {o : Y} {ι : Y → Y} {b : α ↪ Y}

namespace TorusMap.Vanishing
variable (V : U.Vanishing) (A : AbelData g U.abelMap o ι b)

def chart (i j : α) (S : Finset α) (size : S.card + 1 = g) (hi : i ∉ S) (hj : j ∉ S) :
    U.Marking (b i) (b j) o where
  S := S.map b
  card := by simpa using size
  ni := by simpa using hi
  nj := by simpa using hj
  a := (V.labels A (insert i S)).1
  b := (V.labels A (insert i S)).2
  c := (V.labels A (insert j S)).1
  d := (V.labels A (insert j S)).2
  num := by
    intro p hp
    apply (V.on_curve A (S := insert i S) (by rwa [Finset.card_insert_of_notMem hi]) p).mpr
    rw [← Finset.map_insert] at hp
    exact Finset.mem_map.mp hp
  den := by
    intro p hp
    apply (V.on_curve A (S := insert j S) (by rwa [Finset.card_insert_of_notMem hj]) p).mpr
    rw [← Finset.map_insert] at hp
    exact Finset.mem_map.mp hp
  norm₁ := by
    rw [Ne, V.on_curve A (S := insert i S) (by rwa [Finset.card_insert_of_notMem hi])]
    rintro ⟨k,_,e⟩
    exact A.away k e
  norm₂ := by
    rw [Ne, V.on_curve A (S := insert j S) (by rwa [Finset.card_insert_of_notMem hj])]
    rintro ⟨k,_,e⟩
    exact A.away k e
end TorusMap.Vanishing

/-- Labels for the two pairs and the global Abel test. For a torus
the latter is empty. -/
structure Scheme (U : TorusMap Y T) (o : Y) (ι : Y → Y) (b : α ↪ Y) where
  A : AbelData g U.abelMap o ι b
  V : U.Vanishing
  i : α
  j : α
  ne : i ≠ j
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

def readPair (T : Period g) (P Q : Pair g) (v : Vec g) : SphereC :=
  if left T P v = 0 ∧ right T P v = 0 then projection T Q v else projection T P v

lemma readPair_shift (T : Period g) (hs : Tᵀ = T) (P Q : Pair g) (v : Vec g)
    (m n : IntVec g) : readPair T P Q (shift T v m n) = readPair T P Q v := by
  simp only [readPair,projection_period T _ hs,left,right,squared_shift T hs,mul_eq_zero,
    exp_ne_zero,false_or]

theorem readPair_neg (T : Period g) (P Q : Pair g) (v : Vec g) :
    readPair T P Q (-v) = readPair T P Q v := by
  unfold readPair
  apply if_congr _ (projection_involution _ _ _) (projection_involution _ _ _)
  simp only [left,right,squared_neg]

namespace Scheme
variable (H : Scheme U o ι b)

def P := H.V.chart H.A H.i H.j H.S H.sizeS H.iS H.jS
def Q := H.V.chart H.A H.i H.j H.D H.sizeD H.iD H.jD

def X (v : Vec g) := readPair T H.P.pair H.Q.pair v

def tests (v : Vec g) : Prop :=
  g ≠ 1 → ∀ S ∈ family H.B H.C H.c, character T (H.V.labels H.A S).1 (H.V.labels H.A S).2 v = 0

omit [DecidableEq Y] in
theorem tests_iff (v : Vec g) : H.tests v ↔ cls T v ∈ Set.range U.abelMap := by
  by_cases hg : g = 1
  · exact iff_of_true (fun hn => (hn hg).elim) (H.A.genus_one hg _)
  obtain ⟨a,d,e,f,k,l,m⟩ := H.blocks hg
  exact ⟨fun h => (H.V.locate H.A a d e f k l m v).mp (h hg),
    fun h _ => (H.V.locate H.A a d e f k l m v).mpr h⟩

theorem X_lift {v w : Vec g} (h : cls T v = cls T w) : H.X v = H.X w := by
  obtain ⟨m,n,rfl⟩ := (cls_eq _ _ _).mp h
  exact (readPair_shift T U.symm _ _ _ m n).symm

variable [CompactSpace Y] [ConnectedSpace Y]

theorem evaluate (x : U.Coordinate (b H.i) (b H.j)) (deg : U.DegreeAtMostGenus)
    (norm : x.X o = -x.Z o) (p : Y) {v : Vec g} (hv : U.abelMap p = cls T v) :
    H.X v = fraction (x.X p) (x.Z p) := by
  rw [← H.X_lift (v := U.value p) hv]
  exact H.P.two_charts H.Q ((Finset.disjoint_map b).mpr H.disj) x deg
    (b.injective.ne H.ne) norm p

end Scheme
end PolygonLift.Theta
#print axioms PolygonLift.Theta.Scheme.tests_iff
#print axioms PolygonLift.Theta.Scheme.evaluate
