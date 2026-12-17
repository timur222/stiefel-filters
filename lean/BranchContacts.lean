module
public import BranchParity
public import BandVariation
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Set.Infinite

/-! Interpolating a strict descent direction at finitely many contacts.
The argument needs the cardinality of the contact set only. -/
@[expose] public section
open Polynomial
open scoped Classical
noncomputable section
namespace PolygonLift.RealFraction
variable {P Q : ℝ[X]} {n m : ℕ} {μ : ℝ}

/-- If every polynomial direction of degree at most N fails to decrease
the error at some contact, at least N+2 distinct contact points exist. -/
theorem contacts_of_directions {N : ℕ} (f : ℝ → ℝ) (l r c : Fin m → ℝ)
    (hμ : 0 < μ) (h1 : μ < 1) (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hdir : ∀ H : ℝ[X], H.natDegree ≤ N →
      ∃ i, ∃ x ∈ Set.Icc (l i) (r i), |f x - c i| = μ ∧ 0 ≤ (f x - c i) * H.eval x) :
    ∃ S : Finset ℝ, N + 2 ≤ S.card ∧
      ∀ x ∈ S, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |f x - c i| = μ := by
  let T := {x : ℝ | ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |f x - c i| = μ}
  by_cases hT : T.Finite
  · let S := hT.toFinset
    have hS (x : ℝ) : x ∈ S ↔ x ∈ T := hT.mem_toFinset
    refine ⟨S,?_,fun x hx => (hS x).mp hx⟩
    by_contra hn
    let v := fun x => (if 0 < f x then 1 else -1) - f x
    let H := Lagrange.interpolate S id v
    have hi : Set.InjOn (id : ℝ → ℝ) S := fun _ _ _ _ h => h
    have hh : H.natDegree ≤ N :=
      (natDegree_le_of_degree_le (Lagrange.degree_interpolate_le v hi)).trans (by omega)
    obtain ⟨i,x,hx,he,hbad⟩ := hdir H hh
    have ht : x ∈ S := (hS x).mpr ⟨i,hx,he⟩
    have hf : H.eval x = v x := Lagrange.eval_interpolate_at_node v hi ht
    have hsign : (if 0 < f x then 1 else -1 : ℝ) = c i := by
      have hb := abs_le.mp he.le
      rcases hs i with h | h <;> split <;> linarith
    have hm : f x - c i ≠ 0 := abs_pos.mp (he.symm ▸ hμ)
    rw [hf] at hbad
    unfold v at hbad
    rw [hsign] at hbad
    nlinarith [sq_pos_of_ne_zero hm]
  · obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hT (N+2)
    exact ⟨S,hc.ge,fun _ hx => hS hx⟩

/-- The first variation criterion forces the contact count even when the
denominator has different signs on different intervals. -/
theorem contacts_of_first_variation (l r c : Fin m → ℝ)
    (cop : IsCoprime P Q) (hμ : 0 < μ) (h1 : μ < 1)
    (hn : max P.natDegree Q.natDegree ≤ n) (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hvar : ∀ A B : ℝ[X], A.natDegree ≤ n → B.natDegree ≤ n →
      ∃ i, ∃ x ∈ Set.Icc (l i) (r i), |P.eval x / Q.eval x - c i| = μ ∧
        0 ≤ (P.eval x / Q.eval x - c i) * (A * Q - B * P).eval x) :
    ∃ S : Finset ℝ, n + max P.natDegree Q.natDegree + 2 ≤ S.card ∧
      ∀ x ∈ S, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |P.eval x / Q.eval x - c i| = μ := by
  refine contacts_of_directions (fun x => P.eval x / Q.eval x) l r c hμ h1 hs ?_
  intro H hH
  obtain ⟨A,B,hA,hB,h⟩ := variation cop hn hH
  rw [← h]
  exact hvar A B hA hB

private lemma ofReal_eval (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x:ℂ) = ((p.eval x : ℝ) : ℂ) := by
  simpa only [← eval_map] using! (eval₂_at_apply (p := p) (algebraMap ℝ ℂ) x)

theorem realValue_ofReal (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (x : ℝ) : (ofReal P Q cop hd).realValue x = P.eval x / Q.eval x := by
  change (((P.map (algebraMap ℝ ℂ)).eval (x:ℂ)) /
      ((Q.map (algebraMap ℝ ℂ)).eval (x:ℂ))).re = _
  rw [ofReal_eval,ofReal_eval,← Complex.ofReal_div,Complex.ofReal_re]

theorem genus_of_contacts (l r c : Fin m → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hμ : 0 < μ) (h1 : μ < 1) (hn : max P.natDegree Q.natDegree ≤ n)
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    {A : Finset ℝ} (hc : n + max P.natDegree Q.natDegree + 2 ≤ A.card)
    (hA : ∀ x ∈ A, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |P.eval x / Q.eval x - c i| = μ) :
    (ofReal P Q cop hd).branchGenus (toleranceCorners μ) +
      (n - max P.natDegree Q.natDegree) + 3 ≤ 2*m := by
  rw [← degree_ofReal P Q cop hd] at hn hc ⊢
  refine (ofReal P Q cop hd).genus_of_bands hμ h1 hn hc l r c hs ?_ ?_
  · intro i x hx
    obtain ⟨hQ,he⟩ := hb i x hx
    rw [realValue_ofReal]
    refine ⟨?_,he⟩
    change (Q.map (algebraMap ℝ ℂ)).eval (x:ℂ) ≠ 0
    rw [ofReal_eval]
    exact_mod_cast hQ
  · intro x hx
    obtain ⟨i,hi,he⟩ := hA x hx
    exact ⟨i,hi,by rw [realValue_ofReal,he]⟩

/-- A nonconstant fraction cannot agree identically with a constant on
any nondegenerate interval, because every fibre on the sphere is finite. -/
theorem tolerance_pos {l r c : Fin m → ℝ} (cop : IsCoprime P Q)
    (hd : 0 < max P.natDegree Q.natDegree) (hi : ∃ i, l i < r i)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ) : 0 < μ := by
  obtain ⟨i,hi⟩ := hi
  by_contra! hμ
  have hf := (ofReal P Q cop hd).finite_fibre ↑(c i:ℂ)
  apply Set.Icc_infinite hi
  refine (hf.preimage realSphere.injective.injOn).subset ?_
  intro x hx
  obtain ⟨hQ,he⟩ := hb i x hx
  have hx' := sub_eq_zero.mp (abs_nonpos_iff.mp (he.trans hμ))
  change fraction ((P.map (algebraMap ℝ ℂ)).eval (x:ℂ))
    ((Q.map (algebraMap ℝ ℂ)).eval (x:ℂ)) = ↑(c i:ℂ)
  rw [ofReal_eval,ofReal_eval,fraction_of_ne (by exact_mod_cast hQ),
    ← Complex.ofReal_div,hx']

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.contacts_of_directions
#print axioms PolygonLift.RealFraction.genus_of_contacts
#print axioms PolygonLift.RealFraction.contacts_of_first_variation
#print axioms PolygonLift.RealFraction.tolerance_pos
