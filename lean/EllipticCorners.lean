module
public import EllipticNonzero
public import EllipticReal

/-! Exact normalization of the real elliptic cell by its four corner values.
The period used in the characteristic series is 2τ. -/
@[expose] public section
open Complex
open scoped Real ComplexConjugate
noncomputable section
namespace PolygonLift.Theta

def theta00 (τ : ℂ) := character (scalarPeriod τ) 0 0 0
def theta10 (τ : ℂ) := character (scalarPeriod τ) 1 0 0
def cornerScale (τ a : ℂ) := a * theta00 τ / theta10 τ
def outerCorner (τ a : ℂ) := a * theta00 τ ^ 2 / theta10 τ ^ 2

theorem cornerScale_ne {τ a : ℂ} (ht : 0 < τ.im) (ha : a ≠ 0) :
    cornerScale τ a ≠ 0 :=
  div_ne_zero (mul_ne_zero ha (constant₀₀_ne ht)) (constant₁₀_ne ht)

theorem cornerScale_conj {τ a : ℂ} (ht : conj τ = -τ) (ha : conj a = a) :
    conj (cornerScale τ a) = cornerScale τ a := scale_conj ht ha

theorem theta00_eq (τ : ℂ) : theta00 τ = jacobiTheta₂ 0 (2*τ) := by
  simpa [theta00] using! character₁_eq 0 0 τ 0

theorem theta10_eq (τ : ℂ) : theta10 τ =
    exp (π*I*(τ/2)) * jacobiTheta₂ τ (2*τ) := by
  simpa [theta10] using! character₁_eq 1 0 τ 0

private lemma den_eq (τ z : ℂ) : den τ z = jacobiTheta₂ (2*z+1/2) (2*τ) := by
  simp [den,character₁_eq]

private lemma corner_shift (τ z : ℂ) :
    num τ (z+1/2) = -num τ z ∧ den τ (z+1/2) = den τ z := by
  constructor
  · simpa [exp_pi_mul_I] using num_half_shift τ z 1 0
  · rw [den_eq,den_eq,show 2*(z+1/2)+1/2 = 2*z+1/2+1 by ring,jacobiTheta₂_add_left]

private lemma corner_base (τ : ℂ) :
    num τ (-1/4) = theta10 τ ∧ den τ (-1/4) = theta00 τ := by
  constructor
  · rw [num,character₁_eq,theta10_eq]
    simp only [Pi.one_apply,Int.cast_one,one_mul,one_pow]
    ring_nf
  · rw [den_eq,theta00_eq,show (2:ℂ)*(-1/4)+1/2 = 0 by ring]

private lemma corner_translated (τ : ℂ) :
    num τ (-1/4+τ/2) = exp (-(π*I*(τ/2))) * theta00 τ ∧
    den τ (-1/4+τ/2) = exp (-(π*I*(τ/2))) * theta10 τ := by
  constructor
  · rw [num,character₁_eq,theta00_eq]
    simp only [Pi.one_apply,Int.cast_one,one_mul,one_pow]
    rw [show 2*(-1/4+τ/2)+τ+1/2 = 0+2*τ by ring,jacobiTheta₂_add_left',
        ← mul_assoc,← exp_add]
    ring_nf
  · rw [den_eq,theta10_eq,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul,
        show 2*(-1/4+τ/2)+1/2 = τ by ring]

/-- At the two corners displaced by τ/2 the ratio of theta constants is inverted. -/
theorem cell_corners {τ : ℂ} (ht : 0 < τ.im) (a : ℂ) :
    cell τ (cornerScale τ a) (1/4) = ↑a ∧
    cell τ (cornerScale τ a) (-1/4) = ↑(-a) ∧
    cell τ (cornerScale τ a) (1/4+τ/2) = ↑(outerCorner τ a) ∧
    cell τ (cornerScale τ a) (-1/4+τ/2) = ↑(-outerCorner τ a) := by
  have h0 : theta00 τ ≠ 0 := constant₀₀_ne ht
  have h1 : theta10 τ ≠ 0 := constant₁₀_ne ht
  have h2 := mul_ne_zero (exp_ne_zero (-(π*I*(τ/2)))) h1
  obtain ⟨nm,dm⟩ := corner_base τ
  obtain ⟨nt,dt⟩ := corner_translated τ
  obtain ⟨np,dp⟩ := corner_shift τ (-1/4)
  obtain ⟨nu,du⟩ := corner_shift τ (-1/4+τ/2)
  rw [show (-1:ℂ)/4+1/2 = 1/4 by ring,nm] at np
  rw [show (-1:ℂ)/4+1/2 = 1/4 by ring,dm] at dp
  rw [show -1/4+τ/2+1/2 = 1/4+τ/2 by ring,nt] at nu
  rw [show -1/4+τ/2+1/2 = 1/4+τ/2 by ring,dt] at du
  have he (z : ℂ) : cell τ (cornerScale τ a) z =
      fraction (-cornerScale τ a * num τ z) (den τ z) := rfl
  simp only [he,np,dp,nm,dm,nu,du,nt,dt,fraction_of_ne h0,fraction_of_ne h2,
    (OnePoint.coe_injective (X := ℂ)).eq_iff]
  unfold cornerScale outerCorner
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [exp_ne_zero]

/-- For a strictly positive height and a nonzero real inner endpoint,
the normalization is nonzero and both it and the outer endpoint are real. -/
theorem corner_normalization {h a : ℝ} (hh : 0 < h) (ha : a ≠ 0) :
    cornerScale (I*h) a ≠ 0 ∧
    conj (cornerScale (I*h) a) = cornerScale (I*h) a ∧
    conj (outerCorner (I*h) a) = outerCorner (I*h) a := by
  have ht : conj (I*h) = -(I*h) := by simp
  refine ⟨cornerScale_ne (by simpa using hh) (by exact_mod_cast ha),
    cornerScale_conj ht (conj_ofReal a),?_⟩
  unfold outerCorner theta00 theta10
  rw [map_div₀,map_mul,map_pow,map_pow,conj_ofReal,character_zero_conj ht,
    character_zero_conj ht]

end PolygonLift.Theta
#print axioms PolygonLift.Theta.cornerScale_ne
#print axioms PolygonLift.Theta.cornerScale_conj
#print axioms PolygonLift.Theta.cell_corners
#print axioms PolygonLift.Theta.corner_normalization
