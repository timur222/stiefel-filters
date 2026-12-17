module
public import EllipticTile

/-! The two-term determinant and its candidate product have exactly the
same quasi-periods. A shift in either factor has period parameter τ,
whereas the two coordinates of the determinant have parameter 2τ. -/
@[expose] public section
open Matrix Complex
noncomputable section
namespace PolygonLift.Theta

def num (τ z : ℂ) := character (scalarPeriod τ) 1 1 (fun _ => 2*z)
def den (τ z : ℂ) := character (scalarPeriod τ) 0 1 (fun _ => 2*z)

def determinant (τ w z : ℂ) := num τ z * den τ w - num τ w * den τ z
def factorPair (τ w z : ℂ) :=
  num (τ/2) ((z-w)/2) * num (τ/2) ((z+w-1/2)/2)

/-- A half real shift contributes a sign in the odd characteristic. -/
theorem num_half_shift (τ z : ℂ) (m n : ℤ) :
    num τ (z + m/2 + τ*n) =
      exp (Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z + m - n)) * num τ z := by
  let T := scalarPeriod τ
  let v : Vec 1 := fun _ => 2*z
  let M : IntVec 1 := fun _ => m
  let N : IntVec 1 := fun _ => n
  have hs : Tᵀ = T := rfl
  have h : (fun _ : Fin 1 => 2 * (z + m/2 + τ*n)) = shift T v M N := by
    funext j
    simp [shift,v,M,N,T,scalarPeriod,mulVec,dotProduct,embed]
    ring
  unfold num
  rw [h,translate T hs]
  have e : common T v N + ((1 ⬝ᵥ M - N ⬝ᵥ 1 : ℤ) : ℂ) =
      -2*τ*(n:ℂ)^2 - 4*n*z + m - n := by
    simp [common,v,M,N,T,scalarPeriod,mulVec,dotProduct,embed]
    ring
  rw [e]

private theorem coordinate_shift (τ z : ℂ) (m n : ℤ) (a : IntVec 1) :
    character (scalarPeriod τ) a 1 (fun _ => 2*(z + m + τ*n)) =
      exp (Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z - n)) *
        character (scalarPeriod τ) a 1 (fun _ => 2*z) := by
  let T := scalarPeriod τ
  let v : Vec 1 := fun _ => 2*z
  let M : IntVec 1 := fun _ => m
  let N : IntVec 1 := fun _ => n
  have hs : Tᵀ = T := rfl
  have h : (fun _ : Fin 1 => 2 * (z + m + τ*n)) = shift T v (M+M) N := by
    funext j
    simp [shift,v,M,N,T,scalarPeriod,mulVec,dotProduct,embed]
    ring
  rw [h,double_shift T hs]
  have e : common T v N - ((N ⬝ᵥ 1 : ℤ) : ℂ) = -2*τ*(n:ℂ)^2 - 4*n*z - n := by
    simp [common,v,N,T,scalarPeriod,mulVec,dotProduct,embed]
    ring
  rw [e]

theorem num_shift (τ z : ℂ) (m n : ℤ) :
    num τ (z + m + τ*n) = exp (Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z - n)) * num τ z :=
  coordinate_shift τ z m n 1

theorem den_shift (τ z : ℂ) (m n : ℤ) :
    den τ (z + m + τ*n) = exp (Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z - n)) * den τ z :=
  coordinate_shift τ z m n 0

theorem num_reflect (τ z : ℂ) : num τ (1/2-z) = num τ z := by
  have h : (fun _ : Fin 1 => 2 * (1/2-z)) = embed 1 - (fun _ => 2*z) := by
    funext j
    simp [embed]
    ring
  rw [num,h,reflect_character]
  rfl

theorem num_zero (τ : ℂ) : num τ 0 = 0 := by
  have h : num τ (1/2) = -num τ 0 := by
    simpa [exp_pi_mul_I] using num_half_shift τ 0 1 0
  have e := num_reflect τ 0
  rw [sub_zero,h] at e
  exact neg_eq_self.mp e

theorem common_multiplier (τ w z : ℂ) (m n : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ determinant τ w (z + m + τ*n) = c * determinant τ w z ∧
      factorPair τ w (z + m + τ*n) = c * factorPair τ w z := by
  refine ⟨exp (Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z - n)),exp_ne_zero _,?_,?_⟩
  · unfold determinant
    rw [num_shift,den_shift]
    ring
  · unfold factorPair
    rw [show (z + m + τ*n - w)/2 = (z-w)/2 + m/2 + τ/2*n by ring,
      show (z + m + τ*n + w - 1/2)/2 = (z+w-1/2)/2 + m/2 + τ/2*n by ring,
      num_half_shift,num_half_shift,mul_mul_mul_comm,← exp_add]
    rw [show (Real.pi : ℂ)*I*(-2*(τ/2)*(n:ℂ)^2 - 4*n*((z-w)/2) + m - n) +
        Real.pi*I*(-2*(τ/2)*(n:ℂ)^2 - 4*n*((z+w-1/2)/2) + m - n) =
        (m:ℂ)*(2*Real.pi*I) + Real.pi*I*(-2*τ*(n:ℂ)^2 - 4*n*z - n) by ring,
      exp_add,exp_int_mul_two_pi_mul_I,one_mul]

end PolygonLift.Theta
#print axioms PolygonLift.Theta.num_zero
#print axioms PolygonLift.Theta.common_multiplier
