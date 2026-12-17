module
public import BranchContacts
public import BandPerturbation

/-! The branch genus bound for a best real rational approximation.
No prescribed alternating sequence or restriction on the signs of the
denominator across gaps is needed. -/
@[expose] public section
open Polynomial
noncomputable section
namespace PolygonLift.RealFraction
variable {P Q : ℝ[X]} {n m : ℕ} {μ : ℝ}

/-- The contact count follows from minimax optimality. -/
theorem contacts_of_optimal (l r c : Fin m → ℝ)
    (cop : IsCoprime P Q) (hμ : 0 < μ) (h1 : μ < 1)
    (hn : max P.natDegree Q.natDegree ≤ n) (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ) :
    ∃ S : Finset ℝ, n + max P.natDegree Q.natDegree + 2 ≤ S.card ∧
      ∀ x ∈ S, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |P.eval x / Q.eval x - c i| = μ := by
  exact contacts_of_first_variation l r c cop hμ h1 hn hs
    (BandPerturbation.contact l r c hμ hn hb opt)

/-- For a reduced nonconstant minimizer of actual degree d and error
0 < μ < 1, the branch genus satisfies g + (n−d) + 3 ≤ 2m. -/
theorem genus_of_optimal (l r c : Fin m → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hμ : 0 < μ) (h1 : μ < 1) (hn : max P.natDegree Q.natDegree ≤ n)
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ) :
    (ofReal P Q cop hd).branchGenus (toleranceCorners μ) +
      (n - max P.natDegree Q.natDegree) + 3 ≤ 2*m := by
  obtain ⟨S,hc,hS⟩ := contacts_of_optimal l r c cop hμ h1 hn hs hb opt
  exact genus_of_contacts l r c cop hd hμ h1 hn hs hb hc hS

theorem four_band_genus_of_optimal (l r c : Fin 4 → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hμ : 0 < μ) (h1 : μ < 1) (hn : max P.natDegree Q.natDegree ≤ n)
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ) :
    (ofReal P Q cop hd).branchGenus (toleranceCorners μ) ≤ 5 := by
  have h := genus_of_optimal l r c cop hd hμ h1 hn hs hb opt
  omega

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.contacts_of_optimal
#print axioms PolygonLift.RealFraction.genus_of_optimal
#print axioms PolygonLift.RealFraction.four_band_genus_of_optimal
