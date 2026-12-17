module
public import ThetaCurve
public import ThetaReduction
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The period quotient and the single vanishing statement used to
produce the entire finite system. Scalars are evaluated on lifts, and
only the zero test is passed down to the quotient. -/
@[expose] public section
open Matrix Complex Set Filter Topology
open scoped ENat OnePoint
noncomputable section
namespace PolygonLift.Theta
open ThetaLocus
variable {g : ℕ} {Y α : Type} [TopologicalSpace Y]

def periods (T : Period g) : AddSubgroup (Vec g) where
  carrier := {v | ∃ m n : IntVec g, v = embed m + T *ᵥ embed n}
  zero_mem' := by
    refine ⟨0,0,?_⟩
    simp [show embed (0 : IntVec g) = 0 by ext; simp [embed]]
  add_mem' := by
    rintro _ _ ⟨m,n,rfl⟩ ⟨p,q,rfl⟩
    exact ⟨m+p,n+q,by rw [embed_add,embed_add,mulVec_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨m,n,rfl⟩
    have e (x : IntVec g) : embed (-x) = -embed x := by ext; simp [embed]
    exact ⟨-m,-n,by rw [e,e,mulVec_neg]; abel⟩

abbrev Jacobian (T : Period g) := Vec g ⧸ periods T
def cls (T : Period g) : Vec g →+ Jacobian T := QuotientAddGroup.mk' (periods T)

lemma cls_eq (T : Period g) (v w : Vec g) :
    cls T v = cls T w ↔ ∃ m n, w = shift T v m n := by
  rw [cls,QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_,⟨m,n,rfl⟩,rfl⟩
    exact ⟨m,n,by rw [shift,add_assoc]⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨_,⟨m,n,rfl⟩,by simp [shift,add_assoc]⟩

def rep (T : Period g) (v : Jacobian T) : Vec g :=
  (QuotientAddGroup.mk'_surjective (periods T) v).choose

@[simp] theorem cls_rep (T : Period g) (v : Jacobian T) : cls T (rep T v) = v :=
  (QuotientAddGroup.mk'_surjective (periods T) v).choose_spec

lemma change_lift {T : Period g} (hs : Tᵀ = T) (a b : IntVec g)
    {v w : Vec g} (h : cls T v = cls T w) :
    character T a b v = 0 ↔ character T a b w = 0 := by
  obtain ⟨m,n,rfl⟩ := (cls_eq T _ _).mp h
  rw [translate T hs,mul_eq_zero_iff_left (exp_ne_zero _)]

def half (T : Period g) (a b : IntVec g) : Vec g :=
  (1/2 : ℂ) • (embed b + T *ᵥ embed a)

theorem half_exists (T : Period g) (v : Jacobian T) (hv : v + v = 0) :
    ∃ a b, cls T (half T a b) = v := by
  let w := rep T v
  obtain ⟨b,a,e⟩ := (cls_eq T 0 (w+w)).mp (by simp [w,hv])
  have hw : w+w = embed b + T *ᵥ embed a := by simpa [shift] using e
  have E : half T a b = w := by
    rw [half, ← hw, ← two_smul ℂ, smul_smul]
    norm_num
  exact ⟨a,b,E ▸ cls_rep T v⟩

theorem char_zero_iff {T : Period g} (hs : Tᵀ = T) (a b : IntVec g) (v : Vec g) :
    character T a b v = 0 ↔ character T 0 0 (v + half T a b) = 0 := by
  let h := (1/2 : ℂ) • embed a
  let C := h ⬝ᵥ (T *ᵥ h) + 2 * (h ⬝ᵥ v) + h ⬝ᵥ embed b
  have ee (k : IntVec g) :
      exponent T v a b k = C + exponent T (v + half T a b) 0 0 k := by
    have zero : embed (0 : IntVec g) = 0 := by ext; simp [embed]
    simp only [C,exponent,half,h,zero,smul_zero,add_zero,dotProduct_zero,
      mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,symmetry T hs (embed a) (embed k)]
    ring
  have e : character T a b v =
      exp (Real.pi*I*C) * character T 0 0 (v + half T a b) := by
    unfold character
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by rw [ee,mul_add,exp_add]
  rw [e,mul_eq_zero_iff_left (exp_ne_zero _)]

namespace TorusMap
variable {T : Period g} (U : TorusMap Y T)

def abelMap (p : Y) := cls T (U.value p)

/-- A single translate of the classical theta divisor is the image of
the effective divisors of degree g-1. -/
structure Vanishing where
  κ : Jacobian T
  double : κ + κ = 0
  iff_rep : ∀ z, character T 0 0 z = 0 ↔
    ∃ E : Multiset Y, E.card + 1 = g ∧ abel U.abelMap E = cls T z - κ


namespace Vanishing
variable {U : TorusMap Y T} {o : Y} {ι : Y → Y} {b : α ↪ Y}
    (V : U.Vanishing) (A : AbelData g U.abelMap o ι b)

include A in
theorem choices (S : Finset α) :
    ∃ a d, cls T (half T a d) = V.κ + ∑ j ∈ S, U.abelMap (b j) := by
  apply half_exists
  rw [add_add_add_comm,V.double,zero_add,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have e := A.opposite (b i)
  rw [A.fixed] at e
  exact eq_neg_iff_add_eq_zero.mp e

def labels (S : Finset α) : IntVec g × IntVec g :=
  ((V.choices A S).choose,(V.choices A S).choose_spec.choose)

def test (S : Finset α) (v : Jacobian T) :=
  character T (V.labels A S).1 (V.labels A S).2 (rep T v)

theorem riemann : Riemann g U.abelMap b (V.test A) := by
  intro S v
  have he : cls T (half T (V.labels A S).1 (V.labels A S).2) =
      V.κ + ∑ j ∈ S, U.abelMap (b j) := (V.choices A S).choose_spec.choose_spec
  rw [test,char_zero_iff U.symm,V.iff_rep,map_add,cls_rep,he,
    show v + (V.κ + ∑ j ∈ S, U.abelMap (b j)) - V.κ = v + ∑ j ∈ S, U.abelMap (b j) by abel]

theorem test_zero (S : Finset α) (v : Vec g) :
    character T (V.labels A S).1 (V.labels A S).2 v = 0 ↔ V.test A S (cls T v) = 0 :=
  change_lift U.symm _ _ (by simp)

theorem locate [DecidableEq α] {B C : List α} {c : α} (nB : B.Nodup) (nC : C.Nodup)
    (sB : B.length + 2 = g) (sC : C.length + 2 = g)
    (dj : Disjoint B.toFinset C.toFinset) (fB : c ∉ B) (fC : c ∉ C) (v : Vec g) :
    (∀ S ∈ family B C c, character T (V.labels A S).1 (V.labels A S).2 v = 0) ↔
      cls T v ∈ Set.range U.abelMap := by
  simp_rw [V.test_zero A]
  exact A.global_criterion (V.riemann A) nB nC sB sC dj fB fC _

theorem on_curve [DecidableEq α] {S : Finset α} (hs : S.card = g) (p : Y) :
    character T (V.labels A S).1 (V.labels A S).2 (U.value p) = 0 ↔
      ∃ j ∈ S, b j = p :=
  (V.test_zero A S _).trans (A.branch_zero_iff (V.riemann A) hs p)

end Vanishing

end TorusMap
end PolygonLift.Theta
#print axioms PolygonLift.Theta.TorusMap.Vanishing.locate
#print axioms PolygonLift.Theta.TorusMap.Vanishing.on_curve
