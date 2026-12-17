module
public import EllipticDet

/-! Complex conjugation of the cell and its normalizing constants for
a rectangular period lattice. The proof uses the defining characteristic
series, including its half-characteristic phases. -/
@[expose] public section
open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace PolygonLift.Theta

/-- Reindex by k ↦ -k-a, so the shifted summation vector changes sign. -/
theorem scalar_character_conj {τ : ℂ} (ht : conj τ = -τ)
    (a b : IntVec 1) (v : Vec 1) :
    character (scalarPeriod τ) a b (fun j => conj (v j)) =
      conj (character (scalarPeriod τ) a b v) := by
  let e : IntVec 1 ≃ IntVec 1 :=
    ⟨fun k => -k-a,fun k => -k-a,fun k => by simp [sub_eq_add_neg,add_assoc],
      fun k => by simp [sub_eq_add_neg,add_assoc]⟩
  unfold character
  rw [← e.tsum_eq, Complex.conj_tsum]
  apply tsum_congr
  intro k
  rw [← exp_conj]
  congr 1
  simp [exponent,embed,mulVec,dotProduct,e,scalarPeriod,ht,map_ofNat]
  ring

theorem character_zero_conj {τ : ℂ} (ht : conj τ = -τ) (a b : IntVec 1) :
    conj (character (scalarPeriod τ) a b 0) = character (scalarPeriod τ) a b 0 := by
  rw [← scalar_character_conj ht]
  simp only [Pi.zero_apply,map_zero]
  rfl

theorem scale_conj {τ : ℂ} (ht : conj τ = -τ) {a : ℂ} (ha : conj a = a) :
    conj (a * character (scalarPeriod τ) 0 0 0 / character (scalarPeriod τ) 1 0 0) =
      a * character (scalarPeriod τ) 0 0 0 / character (scalarPeriod τ) 1 0 0 := by
  rw [map_div₀,map_mul,ha,character_zero_conj ht,character_zero_conj ht]

theorem num_conj {τ : ℂ} (ht : conj τ = -τ) (z : ℂ) :
    num τ (conj z) = conj (num τ z) := by
  unfold num
  rw [← scalar_character_conj ht]
  simp only [map_mul,map_ofNat]

theorem den_conj {τ : ℂ} (ht : conj τ = -τ) (z : ℂ) :
    den τ (conj z) = conj (den τ z) := by
  unfold den
  rw [← scalar_character_conj ht]
  simp only [map_mul,map_ofNat]

/-- Reflection on the entire sphere, including poles. -/
theorem cell_conj {τ scale : ℂ} (ht : conj τ = -τ) (hs : conj scale = scale) (z : ℂ) :
    cell τ scale (conj z) = sphereConj (cell τ scale z) := by
  change fraction (-scale * num τ (conj z)) (den τ (conj z)) =
    sphereConj (fraction (-scale * num τ z) (den τ z))
  rw [← fraction_conj, map_mul, map_neg, hs, num_conj ht, den_conj ht]

end PolygonLift.Theta

#print axioms PolygonLift.Theta.character_zero_conj
#print axioms PolygonLift.Theta.scale_conj
#print axioms PolygonLift.Theta.cell_conj
