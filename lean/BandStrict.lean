module
public import BandPerturbation
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Coprime.Basic

/-! Strict error bound for a nonconstant minimizer of a two-level problem.
Halving its numerator leaves only the numerator zeros as possible
contacts at error one. A single interpolation polynomial decreases
the error to first order at each such contact. -/
@[expose] public section
open Set Polynomial
noncomputable section
namespace PolygonLift.BandPerturbation

variable {P Q : ℝ[X]} {n m : ℕ} {μ : ℝ} {l r c : Fin m → ℝ}

private theorem zero_interpolation (P Q : ℝ[X]) (c : Fin m → ℝ)
    (hp : P ≠ 0) (disj : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j))) :
    ∃ A : ℝ[X], A.natDegree ≤ P.natDegree ∧
      ∀ i, ∀ x ∈ Icc (l i) (r i), P.eval x = 0 → A.eval x = c i * Q.eval x := by
  classical
  let Z := P.roots.toFinset
  let f := fun x : ℝ => if h : ∃ i, x ∈ Icc (l i) (r i) then
    c h.choose * Q.eval x else 0
  have inj : Set.InjOn (id : ℝ → ℝ) Z := Set.injOn_id _
  refine ⟨Lagrange.interpolate Z id f,?_,?_⟩
  · have le : Z.card ≤ P.natDegree :=
      P.roots.toFinset_card_le.trans (card_roots' P)
    exact (natDegree_le_of_degree_le (Lagrange.degree_interpolate_lt f inj).le).trans le
  · intro i x hx hx0
    have hz : x ∈ Z := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx0)
    have h : ∃ i, x ∈ Icc (l i) (r i) := ⟨i,hx⟩
    have e : h.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (disj hn) h.choose_spec hx
    have hev : eval x (Lagrange.interpolate Z id f) = f x :=
      Lagrange.eval_interpolate_at_node f inj hz
    unfold f at hev
    rw [dite_eq_left h,e] at hev
    exact hev

private lemma half_bound {v c : ℝ} (hc : c = 1 ∨ c = -1) (hb : |v-c| ≤ 1) :
    |(1/2)*v-c| ≤ 1 ∧ (|(1/2)*v-c| = 1 → v = 0) := by
  rw [abs_le] at hb
  constructor
  · rw [abs_le]
    rcases hc with rfl|rfl <;> constructor <;> linarith
  · intro h
    rcases hc with rfl|rfl <;> rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h <;>
      rcases h with h|h <;> linarith

/-- For pairwise disjoint bands with target values ±1 a nonconstant
coprime minimizer has error strictly less than one. -/
theorem strict (cop : IsCoprime P Q) (hd : max P.natDegree Q.natDegree ≤ n)
    (hp : 0 < max P.natDegree Q.natDegree)
    (disj : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j)))
    (hc : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : Optimal l r c n μ) : μ < 1 := by
  have hp0 : P ≠ 0 := by
    rintro rfl
    have hu := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp cop)
    simp [hu] at hp
  have le : μ ≤ 1 := by
    obtain ⟨i,x,_,h⟩ := opt 0 1 (by simp) (by simp) (by simp)
    rcases hc i with e|e <;> simpa [e] using h
  rcases le.eq_or_lt with rfl|lt
  · let R := C (1/2) * P
    have re (x : ℝ) : R.eval x / Q.eval x = (1/2)*(P.eval x / Q.eval x) := by
      simp only [R,eval_mul,eval_C,mul_div_assoc]
    have hr : max R.natDegree Q.natDegree ≤ n :=
      (max_le_max (natDegree_C_mul_le _ _) le_rfl).trans hd
    have bound : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧
        |R.eval x / Q.eval x - c i| ≤ 1 := by
      intro i x hx
      rw [re]
      exact ⟨(hb i x hx).1,(half_bound (hc i) (hb i x hx).2).1⟩
    obtain ⟨A,hA,hval⟩ := zero_interpolation P Q c hp0 disj
    obtain ⟨i,x,hx,he,hpos⟩ := contact l r c zero_lt_one hr bound opt A 0
      (hA.trans ((le_max_left _ _).trans hd)) (by simp)
    have hq := (hb i x hx).1
    rw [re] at he hpos
    have h0 := (half_bound (hc i) (hb i x hx).2).2 he
    have hpz := (div_eq_zero_iff.mp h0).resolve_right hq
    rw [h0,zero_mul,sub_zero,eval_mul,hval i x hx hpz] at hpos
    rcases hc i with e|e <;> rw [e] at hpos <;> nlinarith [sq_pos_of_ne_zero hq]
  · exact lt

end PolygonLift.BandPerturbation
#print axioms PolygonLift.BandPerturbation.strict
