module
public import ThetaProjection

/-! The second theta map. It is well-defined modulo the Abel periods
and invariant under the hyperelliptic involution, even at poles. -/
@[expose] public section
open Matrix Complex
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ}

theorem reflect_character (T : Period g) (a b : IntVec g) (v : Vec g) :
    character T a b (embed b - v) = character T a b v := by
  let e : IntVec g ≃ IntVec g :=
    ⟨fun k => -k-a,fun k => -k-a,fun k => by simp [sub_eq_add_neg,add_assoc],
      fun k => by simp [sub_eq_add_neg,add_assoc]⟩
  unfold character
  rw [← e.tsum_eq]
  apply tsum_congr
  intro k
  let u := embed k + (1/2 : ℂ) • embed a
  have he : embed (-k-a) + (1/2 : ℂ) • embed a = -u := by
    funext j
    simp [embed,u]
    ring
  have hu : u ⬝ᵥ embed b = ((k ⬝ᵥ b : ℤ) : ℂ) + 1/2 * ((a ⬝ᵥ b : ℤ) : ℂ) := by
    rw [show u = _ from rfl,add_dotProduct,smul_dotProduct,smul_eq_mul,embed_dot,embed_dot]
  let l := -2 * (k ⬝ᵥ b) - a ⬝ᵥ b
  have h : exponent T (embed b - v) a b (e k) =
      exponent T v a b k + 2 * (l:ℂ) := by
    change exponent T (embed b-v) a b (-k-a) = _
    unfold exponent
    rw [he]
    change (-u) ⬝ᵥ (T *ᵥ (-u)) + 2 * ((-u) ⬝ᵥ (embed b-v)) + (-u) ⬝ᵥ embed b =
      (u ⬝ᵥ (T *ᵥ u) + 2 * (u ⬝ᵥ v) + u ⬝ᵥ embed b) + _
    simp only [mulVec_neg,neg_dotProduct,dotProduct_neg,dotProduct_sub,hu,l]
    push_cast
    ring
  rw [h, mul_add,exp_add,
    show (Real.pi : ℂ) * I * (2 * (l:ℂ)) = (l:ℂ) * (2 * Real.pi * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one]

/-- At translations by 2m+Tn the multiplier does not depend on a. -/
lemma double_shift (T : Period g) (hs : Tᵀ = T) (v : Vec g) (a b m n : IntVec g) :
    character T a b (shift T v (m+m) n) =
      exp (Real.pi * I * (common T v n - ((n ⬝ᵥ b : ℤ) : ℂ))) * character T a b v := by
  rw [translate T hs,dotProduct_add,Int.cast_sub,Int.cast_add,
    show (Real.pi : ℂ) * I * (common T v n +
        (((a ⬝ᵥ m : ℤ) : ℂ) + ((a ⬝ᵥ m : ℤ) : ℂ) - ((n ⬝ᵥ b : ℤ) : ℂ))) =
      ((a ⬝ᵥ m : ℤ) : ℂ) * (2 * Real.pi * I) +
        Real.pi * I * (common T v n - ((n ⬝ᵥ b : ℤ) : ℂ)) by ring,
    exp_add,exp_int_mul_two_pi_mul_I,one_mul]

def scalarPeriod (tau : ℂ) : Period 1 := fun _ _ => 2 * tau

/-- θ[1,1] = -ϑ₁, θ[0,1] = ϑ₄. The scale includes the theta constants. -/
def cell (tau scale t : ℂ) : SphereC :=
  fraction (-scale * character (scalarPeriod tau) 1 1 (fun _ => 2*t))
    (character (scalarPeriod tau) 0 1 (fun _ => 2*t))

theorem cell_shift (tau scale t : ℂ) (m n : ℤ) :
    cell tau scale (t + m + tau*n) = cell tau scale t := by
  let T := scalarPeriod tau
  let v : Vec 1 := fun _ => 2*t
  let M : IntVec 1 := fun _ => m
  let N : IntVec 1 := fun _ => n
  have hs : Tᵀ = T := rfl
  have h : (fun _ : Fin 1 => 2 * (t + m + tau*n)) = shift T v (M+M) N := by
    funext j
    simp [shift,v,M,N,T,scalarPeriod,mulVec,dotProduct,embed]
    ring
  unfold cell
  rw [h,double_shift T hs, double_shift T hs]
  rw [mul_left_comm, mul_comm (exp _) (-scale * _),mul_comm (exp _) (character _ 0 _ _),
    fraction_cancel (exp_ne_zero _)]

theorem cell_reflect (tau scale t : ℂ) :
    cell tau scale (1/2-t) = cell tau scale t := by
  have h : (fun _ : Fin 1 => 2 * (1/2-t)) = embed 1 - (fun _ => 2*t) := by
    funext j
    simp [embed]
    ring
  unfold cell
  rw [h,reflect_character,reflect_character]

def direction (tau : ℂ) (p q : IntVec g) : Vec g := embed p + tau • embed q

/-- This is the period equation Πc=r+λs, c=p+λq, for the lifted torus map. -/
theorem period_map (T : Period g) (hs : Tᵀ = T) (tau : ℂ) (p q r s : IntVec g)
    (periods : T *ᵥ direction tau p q = direction tau r s)
    (scale t₀ : ℂ) (v : Vec g) (m n : IntVec g) :
    cell tau scale (t₀ + direction tau p q ⬝ᵥ shift T v m n) =
    cell tau scale (t₀ + direction tau p q ⬝ᵥ v) := by
  let c := direction tau p q
  have he : t₀ + c ⬝ᵥ shift T v m n =
      t₀ + c ⬝ᵥ v + ((p ⬝ᵥ m + n ⬝ᵥ r : ℤ) : ℂ) + tau * ((q ⬝ᵥ m + n ⬝ᵥ s : ℤ) : ℂ) := by
    unfold shift
    rw [dotProduct_add,dotProduct_add,symmetry T hs c (embed n)]
    unfold c
    rw [periods]
    simp only [direction,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
      smul_eq_mul,embed_dot,Int.cast_add]
    ring
  rw [he,cell_shift]

/-- At each of the four corner phases the composition descends to the
quotient by v ↦ -v. This is independence of the sheet above x. -/
theorem opposite_sheet (tau scale t₀ : ℂ) (m n : ℤ)
    (corner : 2*t₀ = 1/2 + m + tau*n) (c v : Vec g) :
    cell tau scale (t₀ + c ⬝ᵥ (-v)) = cell tau scale (t₀ + c ⬝ᵥ v) := by
  rw [dotProduct_neg, show t₀ + -(c ⬝ᵥ v) =
    1/2 - (t₀ + c ⬝ᵥ v) + m + tau*n by linear_combination corner,
    cell_shift,cell_reflect]

end PolygonLift.Theta
#print axioms PolygonLift.Theta.period_map
#print axioms PolygonLift.Theta.opposite_sheet
