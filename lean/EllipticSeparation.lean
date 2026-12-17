module
public import EllipticFibre
public import EllipticNonzero

/-! Exact fibres of the Jacobi map. The exceptional points are handled
by openness and closedness of the period relation, so no multiplicity
assumption at a ramification point enters the proof. -/
@[expose] public section
open Complex Topology Set Filter
open scoped OnePoint
noncomputable section
namespace PolygonLift.Theta
variable {τ s : ℂ} (ht : 0 < τ.im) (hs : s ≠ 0)

include ht in
lemma num_analytic (z : ℂ) : AnalyticAt ℂ (num τ) z := character₁_analytic 1 1 ht z

include ht in
lemma den_analytic (z : ℂ) : AnalyticAt ℂ (den τ) z := character₁_analytic 0 1 ht z

include ht hs in
lemma cell_good (z : ℂ) (hz : den τ z = 0) : -s * num τ z ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hs) (fun hn => no_common_zero ht z hn hz)

include ht hs in
lemma cell_det (w z : ℂ) : cell τ s z = cell τ s w ↔ determinant τ w z = 0 := by
  change fraction (-s * num τ z) (den τ z) = fraction (-s * num τ w) (den τ w) ↔ _
  rw [fraction_eq_iff_cross (cell_good ht hs z) (cell_good ht hs w),
      mul_assoc, mul_assoc, mul_right_inj' (neg_ne_zero.mpr hs), determinant, sub_eq_zero]

include ht in
lemma cell_nonconstant : ∃ z w, cell τ s z ≠ cell τ s w := by
  have hd : den τ (τ/2) = 0 := (denominator_zero_iff ht _).mpr ⟨0,0,by simp; ring⟩
  have hn : den τ 0 ≠ 0 := no_common_zero ht 0 (num_zero τ)
  refine ⟨0,τ/2,?_⟩
  change fraction _ (den τ 0) ≠ fraction _ (den τ (τ/2))
  simp [fraction,hn,hd]

include ht hs in
theorem cell_global :
    Continuous (cell τ s) ∧ Function.Surjective (cell τ s) ∧
    ∀ z, cell τ s z ≠ ∞ → AnalyticAt ℂ (planeChart ∘ cell τ s) z :=
  elliptic_onto ht (fun z => -s * num τ z) (den τ)
    (fun z => analyticAt_const.mul (num_analytic ht z)) (den_analytic ht)
    (cell_good ht hs) (cell_shift τ s) (cell_nonconstant (s := s) ht)

include ht hs in
theorem cell_open : IsOpenMap (cell τ s) :=
  elliptic_open (fun z => -s * num τ z) (den τ)
    (fun z => analyticAt_const.mul (num_analytic ht z)) (den_analytic ht)
    (cell_good ht hs) (cell_nonconstant (s := s) ht)

include ht in
lemma half_num_zero (z : ℂ) : num (τ/2) (z/2) = 0 ↔ InLattice τ z := by
  have hp : 0 < (τ/2).im := by simpa using ht
  change character _ _ _ _ = 0 ↔ _
  rw [numerator_zero_iff hp]
  simp [InLattice,show 2*(z/2) = z by ring, show 2*(τ/2) = τ by ring]

include ht in
lemma pair_zero (w z : ℂ) : factorPair τ w z = 0 ↔ Related τ z w := by
  rw [factorPair,mul_eq_zero,half_num_zero ht,half_num_zero ht, Related]

include ht in
lemma pair_analytic (w z : ℂ) : AnalyticAt ℂ (factorPair τ w) z := by
  have hp : 0 < (τ/2).im := by simpa using ht
  exact ((num_analytic hp _).comp (f := fun z : ℂ => (z-w)/2) (by fun_prop)).mul
    ((num_analytic hp _).comp (f := fun z : ℂ => (z+w-1/2)/2) (by fun_prop))

include ht in
lemma pair_simple (w z : ℂ) (hw : ¬InLattice τ (w+w-1/2)) (hz : factorPair τ w z = 0) :
    deriv (factorPair τ w) z ≠ 0 := by
  have hp : 0 < (τ/2).im := by simpa using ht
  let f := num (τ/2)
  let a := fun x : ℂ => (x-w)/2
  let b := fun x : ℂ => (x+w-1/2)/2
  have ha : HasDerivAt a (1/2) z := ((hasDerivAt_id' z).sub_const w).div_const 2
  have hb : HasDerivAt b (1/2) z :=
    (((hasDerivAt_id' z).add_const w).sub_const (1/2)).div_const 2
  have df (x : ℂ) : HasDerivAt f (deriv f x) x :=
    (num_analytic hp x).differentiableAt.hasDerivAt
  have simple (x : ℂ) (h : f x = 0) : deriv f x ≠ 0 := numerator_simple hp h
  have disjoint (h : f (a z) = 0) (k : f (b z) = 0) : False := by
    obtain ⟨m,n,e⟩ := (half_num_zero ht (z-w)).mp h
    obtain ⟨i,j,d⟩ := (half_num_zero ht (z+w-1/2)).mp k
    apply hw
    refine ⟨i-m,j-n,?_⟩
    push_cast
    linear_combination d-e
  change deriv ((f ∘ a) * (f ∘ b)) z ≠ 0
  rw [(((df (a z)).comp z ha).mul ((df (b z)).comp z hb)).deriv]
  change f (a z) * f (b z) = 0 at hz
  rcases mul_eq_zero.mp hz with h|k
  · have hn : f (b z) ≠ 0 := disjoint h
    simp [h,simple _ h,hn]
  · have hn : f (a z) ≠ 0 := fun h => disjoint h k
    simp [k,simple _ k,hn]

include ht hs in
theorem cell_fibre (z w : ℂ) : cell τ s z = cell τ s w ↔
    ∃ m n : ℤ, z = w + m + τ*n ∨ z = 1/2-w + m + τ*n := by
  rw [← related_iff]
  refine ⟨extend_related ht _ (cell_global ht hs).1 (cell_open ht hs) ?_ z w, related_cell s⟩
  intro u v hv huv
  have hol (x : ℂ) : AnalyticAt ℂ (determinant τ v) x :=
    ((num_analytic ht x).mul analyticAt_const).sub (analyticAt_const.mul (den_analytic ht x))
  have zeros (x : ℂ) (hx : factorPair τ v x = 0) :
      determinant τ v x = 0 ∧ deriv (factorPair τ v) x ≠ 0 :=
    ⟨(cell_det ht hs v x).mp (related_cell s ((pair_zero ht v x).mp hx)),
      pair_simple ht v x hv hx⟩
  obtain ⟨c,eq⟩ := proportional_elliptic ht _ _ hol (pair_analytic ht v) zeros
    (common_multiplier τ v)
  have hc : c ≠ 0 := by
    intro he
    have same (x : ℂ) : cell τ s x = cell τ s v := by
      rw [cell_det ht hs,eq,he,zero_mul]
    obtain ⟨x,y,hne⟩ := cell_nonconstant (s := s) ht
    exact hne ((same x).trans (same y).symm)
  rw [cell_det ht hs,eq,mul_eq_zero_iff_left hc,pair_zero ht] at huv
  exact huv

end PolygonLift.Theta
#print axioms PolygonLift.Theta.cell_fibre
