module
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section
open OnePoint Topology Filter Set
namespace PolygonLift
noncomputable section

def planeChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)).symm

@[simp] theorem planeChart_coe (z : ℂ) : planeChart (↑z) = z :=
  OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _

@[simp] theorem planeChart_symm (z : ℂ) : planeChart.symm z = ↑z := rfl
@[simp] theorem planeChart_target : planeChart.target = univ := rfl
@[simp] theorem coe_mem_planeChart (z : ℂ) : (↑z : OnePoint ℂ) ∈ planeChart.source :=
  planeChart.map_target (show z ∈ planeChart.target from mem_univ _)

namespace Inversion
def invert (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim (↑(0 : ℂ)) fun z => if z = 0 then ∞ else ↑z⁻¹

theorem inv_z : invert (↑(0 : ℂ)) = ∞ := by simp [invert]
theorem inv_nz {z : ℂ} (h : z ≠ 0) : invert (↑z) = (↑z⁻¹ : OnePoint ℂ) := by
  simp [invert, h]

theorem twice : Function.Involutive invert := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact inv_z
  | coe z =>
    by_cases h : z = 0
    · subst z; rw [inv_z]; rfl
    · rw [inv_nz h, inv_nz (inv_ne_zero h), inv_inv]

theorem cont : Continuous invert := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  constructor
  · have t : Tendsto Inv.inv (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp t).congr'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    exact (inv_nz hz).symm
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds, inv_z]
      have t := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at t
      apply (t.comp tendsto_inv₀_nhdsNE_zero).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (inv_nz hz).symm
    · have t := OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)
      apply t.congr
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      exact (inv_nz hz).symm

end Inversion
open Inversion
def sphereInv : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := invert
  invFun := invert
  left_inv := twice
  right_inv := twice
  continuous_toFun := cont
  continuous_invFun := cont

@[simp] theorem sphereInv_zero : sphereInv (↑(0 : ℂ)) = ∞ := inv_z
@[simp] theorem sphereInv_infty : sphereInv ∞ = ↑(0 : ℂ) := rfl
@[simp] theorem sphereInv_coe {z : ℂ} (hz : z ≠ 0) : sphereInv (↑z) = ↑z⁻¹ := inv_nz hz
@[simp] theorem sphereInv_apply_apply (x : OnePoint ℂ) : sphereInv (sphereInv x) = x := twice x
@[simp] theorem sphereInv_symm : sphereInv.symm = sphereInv := rfl
end
end PolygonLift
#print axioms PolygonLift.sphereInv
