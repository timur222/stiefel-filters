module
public import EllipticTile
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Tactic.Linarith

/-! Half-period tests and exhaustion of a zero divisor by g marked zeros. -/
@[expose] public section
open Matrix Complex Set Filter Topology
open scoped ENat
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ}

lemma half_multiplier (T : Period g) (v : Vec g) (m n : IntVec g)
    (hv : v + v = embed m + T *ᵥ embed n) :
    common T v (-n) = ((n ⬝ᵥ m : ℤ) : ℂ) := by
  have en : embed (-n) = -embed n := by ext j; simp [embed]
  have h := congrArg (fun w : Vec g => embed n ⬝ᵥ w) hv
  simp only [dotProduct_add,embed_dot] at h
  simp only [common,en,mulVec_neg,neg_dotProduct,dotProduct_neg]
  linear_combination h

/-- An odd characteristic after translation forces an exact zero, on any
lift of a half-period. No vanishing theorem about Jacobians is used. -/
theorem odd_half_zero (T : Period g) (hs : Tᵀ = T) (v : Vec g) (a b m n : IntVec g)
    (hv : v + v = embed m + T *ᵥ embed n)
    (ho : Odd ((a+n) ⬝ᵥ (b+m))) : character T a b v = 0 := by
  have e : shift T v (b-m) (-n) = embed b - v := by
    have en : embed (-n) = -embed n := by ext j; simp [embed]
    have em : embed (b-m) = embed b - embed m := by ext j; simp [embed]
    unfold shift
    rw [en,em,mulVec_neg,show T *ᵥ embed n = v + v - embed m by
      rw [hv,add_sub_cancel_left]]
    ext j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  obtain ⟨k,hk⟩ := ho
  have ex : common T v (-n) + ((a ⬝ᵥ (b-m) - (-n) ⬝ᵥ b : ℤ) : ℂ) =
      2 * ((k - a ⬝ᵥ m : ℤ) : ℂ) + 1 := by
    rw [half_multiplier T v m n hv, ← Int.cast_add]
    norm_cast
    simp only [add_dotProduct,dotProduct_add] at hk
    rw [dotProduct_sub,neg_dotProduct]
    omega
  have h := translate T hs v a b (b-m) (-n)
  rw [e,reflect_character,ex, show (Real.pi : ℂ) * I * (2 * ((k - a ⬝ᵥ m : ℤ) : ℂ) + 1) =
    ((k - a ⬝ᵥ m : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi * I by ring,
    exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I, one_mul, neg_one_mul] at h
  linear_combination h / 2

/-- A degree bound on a section on a compact curve. It is enough to sum
over every finite subset, without any given enumeration of its zeros. -/
def DegreeBound {Y : Type} (ord : Y → ℕ∞) (d : ℕ) : Prop :=
  ∀ s : Finset Y, ∑ y ∈ s, ord y ≤ (d : ℕ∞)

theorem exhaust {Y : Type} [DecidableEq Y] (ord : Y → ℕ∞) (s : Finset Y)
    (hd : DegreeBound ord s.card) (hz : ∀ y ∈ s, ord y ≠ 0) (p : Y) :
    ord p = if p ∈ s then 1 else 0 := by
  have lower (u : Finset Y) (h : u ⊆ s) : (u.card : ℕ∞) ≤ ∑ y ∈ u, ord y := by
    calc
      _ = ∑ _y ∈ u, (1 : ℕ∞) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun y hy => Order.one_le_iff_ne_zero.mpr (hz y (h hy)))
  have aux (u : Finset Y) (h : u ⊆ s) (hp : p ∉ u) :
      ord p + (u.card : ℕ∞) ≤ (s.card : ℕ∞) := by
    have t := hd (insert p u)
    rw [Finset.sum_insert hp] at t
    exact (add_le_add_right (lower u h) _).trans t
  split
  next hp =>
    have h := aux (s.erase p) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    have hcard : s.card = 1 + (s.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      have := Finset.card_pos.mpr ⟨p,hp⟩
      omega
    rw [hcard,Nat.cast_add,Nat.cast_one] at h
    exact le_antisymm ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h)
      (Order.one_le_iff_ne_zero.mpr (hz p hp))
  next hp =>
    have h := aux s (Finset.Subset.refl _) hp
    have ht : ord p + (s.card : ℕ∞) ≤ 0 + (s.card : ℕ∞) := by simpa using h
    exact le_antisymm ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp ht) bot_le

end PolygonLift.Theta
#print axioms PolygonLift.Theta.odd_half_zero
#print axioms PolygonLift.Theta.exhaust
