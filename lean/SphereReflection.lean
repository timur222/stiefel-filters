module
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
open Filter Topology ComplexConjugate
open scoped OnePoint
noncomputable section
namespace PolygonLift

def sphereConj : C(OnePoint ℂ, OnePoint ℂ) :=
  ⟨OnePoint.map conj, OnePoint.continuous_map Complex.conjCLE.continuous
    Complex.conjCLE.toHomeomorph.map_coclosedCompact.le⟩

@[simp] theorem sphereConj_coe (z : ℂ) :
    sphereConj z = (↑(conj z) : OnePoint ℂ) := rfl
@[simp] theorem sphereConj_inf : sphereConj ∞ = ∞ := rfl

theorem sphereConj_inv (x : OnePoint ℂ) : sphereConj (sphereConj x) = x := by
  induction x using OnePoint.rec <;> simp

def planeHeight : C(ℂ, ℝ) :=
  ⟨fun z => z.im / (1 + ‖z‖) / (1 + ‖z‖), by
    have hc : Continuous (fun z : ℂ => 1 + ‖z‖) := continuous_const.add continuous_norm
    have hn : ∀ z : ℂ, 1 + ‖z‖ ≠ 0 := fun _ => by positivity
    exact (Complex.continuous_im.div hc hn).div hc hn⟩

def sphereHeight : C(OnePoint ℂ, ℝ) :=
  OnePoint.continuousMapMk planeHeight 0 (by
    rw [coclosedCompact_eq_cocompact]
    have h : Tendsto (fun z : ℂ => 1 + ‖z‖) (cocompact ℂ) atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        tendsto_norm_cocompact_atTop
    refine squeeze_zero_norm (fun z => ?_) h.inv_tendsto_atTop
    change ‖z.im / (1 + ‖z‖) / (1 + ‖z‖)‖ ≤ (1 + ‖z‖)⁻¹
    have hp : 0 < 1 + ‖z‖ := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hp, ← one_div]
    exact div_le_div_of_nonneg_right ((div_le_one hp).mpr
      ((Complex.abs_im_le_norm z).trans (le_add_of_nonneg_left zero_le_one))) hp.le)

@[simp] theorem sphereHeight_coe (z : ℂ) :
    sphereHeight z = z.im / (1 + ‖z‖) / (1 + ‖z‖) := rfl
@[simp] theorem sphereHeight_inf : sphereHeight ∞ = 0 := rfl

theorem sphereHeight_neg (x : OnePoint ℂ) : sphereHeight (sphereConj x) = -sphereHeight x := by
  induction x using OnePoint.rec <;> simp [neg_div]

theorem sphereConj_fixed (x : OnePoint ℂ) (hx : sphereHeight x = 0) : sphereConj x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hn : 1 + ‖z‖ ≠ 0 := by positivity
    have hi : z.im = 0 := by simpa [div_eq_zero_iff, hn] using hx
    rw [sphereConj_coe]
    exact congrArg (fun w : ℂ => (↑w : OnePoint ℂ)) (Complex.ext rfl (by simp [hi]))

end PolygonLift
#print axioms PolygonLift.sphereConj_fixed
