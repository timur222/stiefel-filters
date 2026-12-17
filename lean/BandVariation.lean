module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination

/-! All first-order numerators for a coprime rational function.
Reduce one Bézout coefficient modulo a polynomial of maximal degree.
The degree of the other coefficient follows from the identity. -/
@[expose] public section
open Polynomial
namespace PolygonLift

private theorem variation_aux {P Q H : ℝ[X]} {n : ℕ} (cop : IsCoprime P Q)
    (hq : Q ≠ 0) (hpq : P.natDegree ≤ Q.natDegree) (hd : Q.natDegree ≤ n)
    (hh : H.natDegree ≤ n + Q.natDegree) :
    ∃ A B : ℝ[X], A.natDegree ≤ n ∧ B.natDegree ≤ n ∧ A*Q+B*P=H := by
  obtain ⟨a,b,e⟩ := cop
  let B := H*a % Q
  let A := H*b + (H*a / Q)*P
  have he : A*Q+B*P=H := by
    unfold A B
    linear_combination H * e + P * (EuclideanDomain.mod_add_div (H*a) Q)
  have hB : B.natDegree ≤ n :=
    (natDegree_le_natDegree (degree_mod_lt _ hq).le).trans hd
  refine ⟨A,B,?_,hB,he⟩
  by_cases ha : A = 0
  · simp [ha]
  have hprod : (B*P).natDegree ≤ n + Q.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add hB hpq)
  have bound : (A*Q).natDegree ≤ n + Q.natDegree := by
    rw [eq_sub_iff_add_eq.mpr he]
    exact (natDegree_sub_le _ _).trans (max_le hh hprod)
  rw [natDegree_mul ha hq] at bound
  exact Nat.le_of_add_le_add_right bound

/-- Every polynomial of degree at most n + max(deg P, deg Q) occurs
as A Q - B P, with both variations of degree at most n. Constant and
zero P or Q are allowed when the pair is coprime. -/
theorem variation {P Q H : ℝ[X]} {n : ℕ} (cop : IsCoprime P Q)
    (hd : max P.natDegree Q.natDegree ≤ n)
    (hh : H.natDegree ≤ n + max P.natDegree Q.natDegree) :
    ∃ A B : ℝ[X], A.natDegree ≤ n ∧ B.natDegree ≤ n ∧ A*Q-B*P=H := by
  have cases : (Q ≠ 0 ∧ P.natDegree ≤ Q.natDegree) ∨
      (P ≠ 0 ∧ Q.natDegree ≤ P.natDegree) := by
    by_cases hq : Q = 0
    · exact Or.inr ⟨cop.ne_zero_or_ne_zero.resolve_right (not_not.mpr hq),by simp [hq]⟩
    by_cases hp : P = 0
    · exact Or.inl ⟨hq,by simp [hp]⟩
    rcases le_total P.natDegree Q.natDegree with h|h
    · exact Or.inl ⟨hq,h⟩
    · exact Or.inr ⟨hp,h⟩
  rcases cases with ⟨hq,h⟩|⟨hp,h⟩
  · rw [max_eq_right h] at hd hh
    obtain ⟨A,B,ha,hb,e⟩ := variation_aux cop hq h hd hh
    exact ⟨A,-B,ha,by simpa using hb,by simpa using e⟩
  · rw [max_eq_left h] at hd hh
    obtain ⟨B,A,hb,ha,e⟩ := variation_aux cop.symm hp h hd hh
    exact ⟨A,-B,ha,by simpa using hb,by simpa [add_comm] using e⟩

end PolygonLift
#print axioms PolygonLift.variation
