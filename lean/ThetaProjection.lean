module
public import SphereFraction
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Riemann theta with half-integral characteristics, in the unit-period
normalisation. The translation identity is proved by reindexing the actual
series. The arguments work for any symmetric complex matrix. To interpret
the sums analytically one takes a matrix with positive imaginary part. -/
@[expose] public section
open Matrix Complex
open scoped Real
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ}

abbrev Vec (g : ℕ) := Fin g → ℂ
abbrev IntVec (g : ℕ) := Fin g → ℤ
abbrev Period (g : ℕ) := Matrix (Fin g) (Fin g) ℂ

def embed (a : IntVec g) : Vec g := fun j => a j

lemma embed_add (a b : IntVec g) : embed (a+b) = embed a + embed b := by
  ext j
  simp [embed]

lemma embed_dot (a b : IntVec g) : embed a ⬝ᵥ embed b = ((a ⬝ᵥ b : ℤ) : ℂ) := by
  simp [embed,dotProduct]

def exponent (T : Period g) (v : Vec g) (a b k : IntVec g) : ℂ :=
  let u := embed k + (1/2 : ℂ) • embed a
  u ⬝ᵥ (T *ᵥ u) + 2 * (u ⬝ᵥ v) + u ⬝ᵥ embed b

def character (T : Period g) (a b : IntVec g) (v : Vec g) : ℂ :=
  ∑' k : IntVec g, exp (Real.pi * I * exponent T v a b k)

def shift (T : Period g) (v : Vec g) (m n : IntVec g) : Vec g :=
  v + embed m + T *ᵥ embed n

def common (T : Period g) (v : Vec g) (n : IntVec g) : ℂ :=
  -(embed n ⬝ᵥ (T *ᵥ embed n)) - 2 * (embed n ⬝ᵥ v)

lemma symmetry (T : Period g) (hs : Tᵀ = T) (x y : Vec g) :
    x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
  have hx : x ᵥ* T = T *ᵥ x := by rw [← vecMul_transpose,hs]
  rw [dotProduct_mulVec,hx,dotProduct_comm]

theorem exponent_shift (T : Period g) (hs : Tᵀ = T) (v : Vec g)
    (a b k m n : IntVec g) :
    exponent T (shift T v m n) a b k =
      common T v n + ((a ⬝ᵥ m - n ⬝ᵥ b : ℤ) : ℂ) +
      exponent T v a b (k+n) + 2 * ((k ⬝ᵥ m : ℤ) : ℂ) := by
  let u := embed k + (1/2 : ℂ) • embed a
  have hu : u ⬝ᵥ embed m = ((k ⬝ᵥ m : ℤ) : ℂ) + 1/2 * ((a ⬝ᵥ m : ℤ) : ℂ) := by
    rw [show u = _ from rfl,add_dotProduct,smul_dotProduct,smul_eq_mul,embed_dot,embed_dot]
  unfold exponent shift common
  rw [embed_add,add_right_comm (embed k) (embed n)]
  change u ⬝ᵥ (T *ᵥ u) + 2 * (u ⬝ᵥ (v + embed m + T *ᵥ embed n)) + u ⬝ᵥ embed b =
    _ + ((u + embed n) ⬝ᵥ (T *ᵥ (u + embed n)) + 2 * ((u + embed n) ⬝ᵥ v) +
      (u + embed n) ⬝ᵥ embed b) + _
  simp only [mulVec_add,add_dotProduct,dotProduct_add,hu,embed_dot,Int.cast_sub,
    symmetry T hs (embed n) u]
  ring

theorem translate (T : Period g) (hs : Tᵀ = T) (v : Vec g) (a b m n : IntVec g) :
    character T a b (shift T v m n) =
      exp (Real.pi * I * (common T v n + ((a ⬝ᵥ m - n ⬝ᵥ b : ℤ) : ℂ))) *
        character T a b v := by
  unfold character
  rw [← tsum_mul_left, ← (Equiv.addRight n).tsum_eq
    (fun k => exp (Real.pi * I * (common T v n + ((a ⬝ᵥ m - n ⬝ᵥ b : ℤ) : ℂ))) *
      exp (Real.pi * I * exponent T v a b k))]
  apply tsum_congr
  intro k
  rw [exponent_shift T hs, mul_add, exp_add,
    show (Real.pi : ℂ) * I * (2 * ((k ⬝ᵥ m : ℤ) : ℂ)) =
         ((k ⬝ᵥ m : ℤ) : ℂ) * (2 * Real.pi * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one, mul_add, exp_add]
  rfl

theorem squared_shift (T : Period g) (hs : Tᵀ = T) (v : Vec g) (a b m n : IntVec g) :
    character T a b (shift T v m n) ^ 2 =
      exp (2 * Real.pi * I * common T v n) * character T a b v ^ 2 := by
  let l := a ⬝ᵥ m - n ⬝ᵥ b
  rw [translate T hs,mul_pow,pow_two,← exp_add,
    show (Real.pi : ℂ) * I * (common T v n + (l:ℂ)) +
      Real.pi * I * (common T v n + (l:ℂ)) =
      (l:ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * common T v n by ring,
    exp_add,exp_int_mul_two_pi_mul_I,one_mul]

lemma neg_index (T : Period g) (v : Vec g) (a b k : IntVec g) :
    exponent T (-v) a b (-k-a) =
      -((a ⬝ᵥ b : ℤ) : ℂ) + exponent T v a b k + 2 * ((-(k ⬝ᵥ b) : ℤ) : ℂ) := by
  let u := embed k + (1/2 : ℂ) • embed a
  have he : embed (-k-a) + (1/2 : ℂ) • embed a = -u := by
    funext j
    simp [embed,u]
    ring
  have hu : u ⬝ᵥ embed b = ((k ⬝ᵥ b : ℤ) : ℂ) + 1/2 * ((a ⬝ᵥ b : ℤ) : ℂ) := by
    rw [show u = _ from rfl,add_dotProduct,smul_dotProduct,smul_eq_mul,embed_dot,embed_dot]
  unfold exponent
  rw [he]
  change (-u) ⬝ᵥ (T *ᵥ (-u)) + 2 * ((-u) ⬝ᵥ (-v)) + (-u) ⬝ᵥ embed b =
    _ + (u ⬝ᵥ (T *ᵥ u) + 2 * (u ⬝ᵥ v) + u ⬝ᵥ embed b) + _
  simp only [mulVec_neg,neg_dotProduct,dotProduct_neg,hu,Int.cast_neg]
  ring

theorem squared_neg (T : Period g) (v : Vec g) (a b : IntVec g) :
    character T a b (-v) ^ 2 = character T a b v ^ 2 := by
  let e : IntVec g ≃ IntVec g :=
    ⟨fun k => -k-a,fun k => -k-a,fun k => by simp [sub_eq_add_neg,add_assoc],
      fun k => by simp [sub_eq_add_neg,add_assoc]⟩
  let l := -(a ⬝ᵥ b)
  have he : character T a b (-v) =
      exp (Real.pi * I * (l:ℂ)) * character T a b v := by
    unfold character
    rw [← e.tsum_eq,← tsum_mul_left]
    apply tsum_congr
    intro k
    change exp (Real.pi * I * exponent T (-v) a b (-k-a)) = _
    rw [neg_index,mul_add,exp_add,
      show (Real.pi : ℂ) * I * (2 * ((-(k ⬝ᵥ b) : ℤ) : ℂ)) =
           ((-(k ⬝ᵥ b) : ℤ) : ℂ) * (2 * Real.pi * I) by ring,
      exp_int_mul_two_pi_mul_I, mul_one, mul_add, exp_add]
    simp only [l,Int.cast_neg]
  rw [he,mul_pow,pow_two,← exp_add,show (Real.pi:ℂ)*I*(l:ℂ) + Real.pi*I*(l:ℂ) =
    (l:ℂ)*(2*Real.pi*I) by ring,exp_int_mul_two_pi_mul_I,one_mul]

/-- Two characteristics and a normalizing point, as in the Julia quotient. -/
structure Pair (g : ℕ) where
  a : IntVec g
  b : IntVec g
  c : IntVec g
  d : IntVec g
  origin : Vec g

variable (T : Period g) (p : Pair g)

def left (v : Vec g) := character T p.a p.b v ^ 2 * character T p.c p.d p.origin ^ 2
def right (v : Vec g) := character T p.c p.d v ^ 2 * character T p.a p.b p.origin ^ 2

/-- Normalization x(origin)=-1, zero and pole of the ratio over x=0 and x=1.
Use another pair at simultaneous zeros, as in the numerical evaluator. -/
def projection (v : Vec g) : SphereC :=
  fraction (left T p v) (left T p v - 2 * right T p v)

theorem projection_period (hs : Tᵀ = T) (v : Vec g) (m n : IntVec g) :
    projection T p (shift T v m n) = projection T p v := by
  let c := exp (2 * Real.pi * I * common T v n)
  have h : left T p (shift T v m n) = left T p v * c := by
    unfold left c
    rw [squared_shift T hs]
    ring
  have k : right T p (shift T v m n) = right T p v * c := by
    unfold right c
    rw [squared_shift T hs]
    ring
  unfold projection
  rw [h,k,← mul_assoc,← sub_mul,fraction_cancel (exp_ne_zero _)]

theorem projection_involution (v : Vec g) :
    projection T p (-v) = projection T p v := by
  simp only [projection,left,right,squared_neg]

/-- Once the divisor identity yields the cross ratio, the projective
formula recovers x even when x = 1 (the pole of that cross ratio). -/
theorem projection_recovers (v : Vec g) (x : ℂ)
    (nonbase : left T p v ≠ 0 ∨ right T p v ≠ 0)
    (h : (x-1)*left T p v = 2*x*right T p v) : projection T p v = ↑x := by
  have he : x * (left T p v - 2 * right T p v) = left T p v := by linear_combination h
  have hn : left T p v - 2 * right T p v ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    rcases nonbase with ha|hb
    · exact ha he.symm
    · rw [← he,zero_sub,neg_eq_zero,mul_eq_zero] at hz
      exact hb (hz.resolve_left (by norm_num))
  rw [projection,fraction_of_ne hn,(div_eq_iff hn).mpr he.symm]

end PolygonLift.Theta
#print axioms PolygonLift.Theta.projection_period
#print axioms PolygonLift.Theta.projection_involution
#print axioms PolygonLift.Theta.projection_recovers
