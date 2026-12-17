module
public import MarkedCover
public import BranchOptimal
public import BandStrict
public import JacobiDegree

/-! The two-level minimax problem on arbitrary disjoint real intervals.
The conclusion includes the Jacobi tile with the prescribed tolerance
corners. The integer g is computed from the four homogeneous fibres.
No cut data, theta constants or contact sets are provided by the caller. -/
@[expose] public section
open Complex Set Polynomial
open scoped OnePoint Classical
noncomputable section
namespace PolygonLift.RealFraction
open Theta

variable {P Q : ℝ[X]} {n m : ℕ} {μ : ℝ}

/-- The degree bound does not require full alternation. Only the number
of distinct contacts is used, proved by polynomial interpolation. -/
theorem optimal_rectangle (l r c : Fin m → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hn : max P.natDegree Q.natDegree ≤ n)
    (hi : ∃ i, l i < r i)
    (disj : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j)))
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ) :
    let F := ofReal P Q cop hd
    let D := toleranceCorners μ
    let g := F.branchGenus D
    0 < μ ∧ μ < 1 ∧ (F.branchSet D).card = 2*g+2 ∧
    1 ≤ g ∧ g + (n - F.degree) + 3 ≤ 2*m ∧
    ∃ (h : ℝ) (s : ℂ) (M : RectangleMap),
      RectangleData F (I*h) s (↑(1-μ:ℝ)) (↑(1+μ:ℝ)) ∧ F.JacobiPresentation M h s 1 ∧
      endpoints (↑(1-μ:ℝ)) (↑(1+μ:ℝ)) = D := by
  intro F D g
  have hμ := tolerance_pos cop hd hi hb
  have hu := BandPerturbation.strict cop hn hd disj hs hb opt
  obtain ⟨eq,pos,_⟩ := F.branch_genus (toleranceCorners_card hμ hu)
  exact ⟨hμ,hu,eq,pos,by
    simpa only [F,g,D,degree_ofReal] using genus_of_optimal l r c cop hd hμ hu hn hs hb opt,
    data_of_tolerance F hμ hu⟩

theorem four_interval_bound (l r c : Fin 4 → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hn : max P.natDegree Q.natDegree ≤ n)
    (hi : ∃ i, l i < r i)
    (disj : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j)))
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ) :
    (ofReal P Q cop hd).branchGenus (toleranceCorners μ) ≤ 5 := by
  have h := (optimal_rectangle l r c cop hd hn hi disj hs hb opt).2.2.2.2.1
  omega

/-- The cardinality bound concerns the global tests, before solving the
phase equation. It does not bound the number of Newton iterations. -/
theorem four_interval_system_size (l r c : Fin 4 → ℝ)
    (cop : IsCoprime P Q) (hd : 0 < max P.natDegree Q.natDegree)
    (hn : max P.natDegree Q.natDegree ≤ n)
    (hi : ∃ i, l i < r i)
    (disj : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j)))
    (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : BandPerturbation.Optimal l r c n μ)
    {τ s a b : ℂ}
    (d : RectangleData (ofReal P Q cop hd) τ s a b)
    (he : endpoints a b = toleranceCorners μ)
    [TopologicalSpace (CoverPoint (ofReal P Q cop hd) τ s a b)]
    {T : Period ((ofReal P Q cop hd).branchGenus (endpoints a b))}
    {U : TorusMap (CoverPoint (ofReal P Q cop hd) τ s a b) T}
    {o : CoverPoint (ofReal P Q cop hd) τ s a b} (H : Scheme U o d.invol (d.mark o)) :
    (d.indices H).card ≤ 19 := by
  refine (d.indices_bound H).trans ?_
  rw [he]
  have h := four_interval_bound l r c cop hd hn hi disj hs hb opt
  omega

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.optimal_rectangle
#print axioms PolygonLift.RealFraction.four_interval_bound
#print axioms PolygonLift.RealFraction.four_interval_system_size
