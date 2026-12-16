module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial
namespace PolygonLift

theorem wronskian_ne_zero (P Q : Polynomial ℂ) (hc : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) :
    P.derivative * Q - P * Q.derivative ≠ 0 := by
  intro h
  have hw : wronskian P Q = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  obtain ⟨hp,hq⟩ := hc.wronskian_eq_zero_iff.mp hw
  simp [derivative_eq_zero.mp hp,
        derivative_eq_zero.mp hq] at hd

/-- At a regular finite value avoiding the image of infinity, the fibre
is enumerated by the maximum degree of the two polynomials. -/
noncomputable def fibreEquiv (P Q : Polynomial ℂ) (t : ℂ)
    (lead : P.coeff (max P.natDegree Q.natDegree) -
      t * Q.coeff (max P.natDegree Q.natDegree) ≠ 0)
    (reg : ∀ z, (P - C t * Q).eval z = 0 →
      P.derivative.eval z * Q.eval z - P.eval z * Q.derivative.eval z ≠ 0) :
    Fin (max P.natDegree Q.natDegree) ≃ {z : ℂ // (P - C t * Q).eval z = 0} := by
  classical
  let f := P - C t * Q
  let d := max P.natDegree Q.natDegree
  have hl : f.coeff d ≠ 0 := by simpa [f, coeff_C_mul] using lead
  have hf : f ≠ 0 := by intro h; exact hl (by simp [h])
  have hd : f.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ hl
    have hu : (C t * Q).natDegree ≤ Q.natDegree :=
      (natDegree_mul_le).trans (by simp)
    exact (natDegree_sub_le _ _).trans (max_le_max le_rfl hu)
  have hn : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    apply le_of_not_gt
    intro h
    obtain ⟨h₁,h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hf).mp h
    apply reg z h₁
    simp [IsRoot, f, derivative_mul] at h₁ h₂
    rw [sub_eq_zero.mp h₁, sub_eq_zero.mp h₂]
    ring
  have hc : Fintype.card f.roots.toFinset = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      IsAlgClosed.card_roots_eq_natDegree, hd]
  refine (Fintype.equivFinOfCardEq hc).symm.trans ?_
  exact Equiv.subtypeEquivRight (fun z =>
    (Multiset.mem_toFinset).trans (mem_roots hf))

end PolygonLift

#print axioms PolygonLift.fibreEquiv
#print axioms PolygonLift.wronskian_ne_zero
