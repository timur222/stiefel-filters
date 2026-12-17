module
public import RationalTiles

/-! Counting the odd corner fibres of a nonconstant rational map on the
complex sphere. Finite multiplicities come from polynomial roots. At infinity
the multiplicity is the degree lost from the homogenized fibre equation. -/
@[expose] public section
open Polynomial
open scoped OnePoint Classical
noncomputable section
namespace PolygonLift.RealFraction
variable (F : RealFraction)

/-- The equation for a finite target value. -/
def fibrePoly (t : ℂ) : ℂ[X] := F.P - C t * F.Q

/-- Homogenize a polynomial divisor to degree d by assigning its missing
degree to infinity. -/
def sphereRoots (p : ℂ[X]) (d : ℕ) : Multiset SphereC :=
  p.roots.map ((↑) : ℂ → SphereC) + Multiset.replicate (d - p.natDegree) ∞

def valueFibre (t : ℂ) : Multiset SphereC := sphereRoots (F.fibrePoly t) F.degree

def cornerFibre (D : Finset ℂ) : Multiset SphereC := ∑ t ∈ D, F.valueFibre t

def branchSet (D : Finset ℂ) : Finset SphereC :=
  (F.cornerFibre D).toFinset.filter (fun x => Odd ((F.cornerFibre D).count x))

/-- Numerical genus given by the double-cover branch count. -/
def branchGenus (D : Finset ℂ) : ℕ := (F.branchSet D).card / 2 - 1

theorem sphereRoots_card {p : ℂ[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    (sphereRoots p d).card = d := by
  rw [sphereRoots,Multiset.card_add,Multiset.card_map,IsAlgClosed.card_roots_eq_natDegree,
      Multiset.card_replicate,Nat.add_sub_of_le h]

theorem sphereRoots_count (p : ℂ[X]) (d : ℕ) (z : ℂ) :
    (sphereRoots p d).count (↑z) = p.rootMultiplicity z := by
  rw [sphereRoots,Multiset.count_add,Multiset.count_map_eq_count' _ _ OnePoint.coe_injective,
      count_roots,Multiset.count_replicate]
  simp

theorem sphereRoots_infty (p : ℂ[X]) (d : ℕ) :
    (sphereRoots p d).count ∞ = d - p.natDegree := by
  have hn : (∞ : SphereC) ∉ p.roots.map ((↑) : ℂ → SphereC) := by simp
  rw [sphereRoots,Multiset.count_add,Multiset.count_eq_zero_of_notMem hn,zero_add,
    Multiset.count_replicate_self]

theorem W_eq_wr (t : ℂ) : F.W = wronskian F.Q (F.fibrePoly t) := by
  simp only [W,wronskian,fibrePoly,map_sub,derivative_mul,derivative_C]
  ring

theorem fibrePoly_ne (t : ℂ) : F.fibrePoly t ≠ 0 := by
  intro h
  exact F.W_ne (by rw [F.W_eq_wr t,h,wronskian_zero_right])

theorem fibrePoly_degree (t : ℂ) : (F.fibrePoly t).natDegree ≤ F.degree := by
  have hu : (C t * F.Q).natDegree ≤ F.Q.natDegree :=
    natDegree_mul_le.trans (by simp)
  exact (natDegree_sub_le _ _).trans (max_le_max le_rfl hu)

theorem valueFibre_card (t : ℂ) : (F.valueFibre t).card = F.degree :=
  sphereRoots_card (F.fibrePoly_degree t)

theorem cornerFibre_card {D : Finset ℂ} (hD : D.card = 4) :
    (F.cornerFibre D).card = 4 * F.degree := by
  simp [cornerFibre,F.valueFibre_card,hD]

private lemma coeff_top_iff {p : ℂ[X]} {d : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ d) :
    p.coeff d = 0 ↔ p.natDegree < d := by
  refine ⟨fun h => lt_of_le_of_ne hd ?_,coeff_eq_zero_of_natDegree_lt⟩
  rintro rfl
  rw [coeff_natDegree] at h
  exact leadingCoeff_ne_zero.mpr hp h

theorem mem_valueFibre (x : SphereC) (t : ℂ) :
    x ∈ F.valueFibre t ↔ F.R x = ↑t := by
  induction x using OnePoint.rec with
  | coe z =>
    rw [F.eq_value]
    change (↑z : SphereC) ∈ sphereRoots (F.fibrePoly t) F.degree ↔ (F.fibrePoly t).IsRoot z
    rw [← Multiset.count_pos,sphereRoots_count,← count_roots,Multiset.count_pos,
        mem_roots (F.fibrePoly_ne t)]
  | infty =>
    rw [← Multiset.count_pos,valueFibre,sphereRoots_infty,tsub_pos_iff_lt,
      ← coeff_top_iff (F.fibrePoly_ne t) (F.fibrePoly_degree t)]
    change (F.fibrePoly t).coeff F.degree = 0 ↔
      fraction (F.P.coeff F.degree) (F.Q.coeff F.degree) = ↑t
    rw [fibrePoly,coeff_sub,coeff_C_mul,sub_eq_zero]
    by_cases h : F.Q.coeff F.degree = 0
    · simp [fraction,h,F.at_infty h]
    rw [fraction_of_ne h,OnePoint.coe_eq_coe,div_eq_iff h]

theorem mem_cornerFibre (D : Finset ℂ) (x : SphereC) :
    x ∈ F.cornerFibre D ↔ ∃ t ∈ D, F.R x = ↑t := by
  rw [← Multiset.count_pos,cornerFibre,Multiset.count_sum',Finset.sum_pos_iff_of_nonneg
    (by intros; exact Nat.zero_le _)]
  simp only [Multiset.count_pos,F.mem_valueFibre]

theorem cornerFibre_count {D : Finset ℂ} {x : SphereC} {t : ℂ}
    (ht : t ∈ D) (hx : F.R x = ↑t) :
    (F.cornerFibre D).count x = (F.valueFibre t).count x := by
  rw [cornerFibre,Multiset.count_sum']
  apply Finset.sum_eq_single_of_mem t ht
  intro u _ hu
  apply Multiset.count_eq_zero_of_notMem
  rw [F.mem_valueFibre,hx,OnePoint.coe_eq_coe]
  exact Ne.symm hu

/-- Cancellation in the leading coefficient. In particular this retains the
ramification at infinity when the fibre polynomial has smaller degree. -/
theorem W_degree_fibre (t : ℂ) :
    F.W.natDegree < F.Q.natDegree + (F.fibrePoly t).natDegree := by
  have hn := F.W_ne
  rw [F.W_eq_wr t] at hn ⊢
  exact natDegree_wronskian_lt_add hn

theorem W_degree : F.W.natDegree ≤ 2 * F.degree - 2 := by
  have hq : F.Q.natDegree ≤ F.degree := le_max_right _ _
  by_cases hh : F.Q.coeff F.degree = 0
  · have hn : F.Q ≠ 0 := by
      intro h
      exact F.W_ne (by simp [W,h])
    have := (coeff_top_iff hn hq).mp hh
    have := F.W_degree_fibre 0
    have := F.fibrePoly_degree 0
    omega
  · let t := F.P.coeff F.degree / F.Q.coeff F.degree
    have hf : (F.fibrePoly t).natDegree < F.degree := by
      rw [← coeff_top_iff (F.fibrePoly_ne t) (F.fibrePoly_degree t),fibrePoly,
        coeff_sub,coeff_C_mul,sub_eq_zero]
      exact (div_mul_cancel₀ _ hh).symm
    have := F.W_degree_fibre t
    omega

/-- The projective Wronskian divisor including infinity. -/
def ramification : Multiset SphereC := sphereRoots F.W (2 * F.degree - 2)

theorem ramification_card : F.ramification.card = 2 * F.degree - 2 :=
  sphereRoots_card F.W_degree

theorem valueFibre_ramification (t : ℂ) (x : SphereC) :
    (F.valueFibre t).count x - 1 ≤ F.ramification.count x := by
  unfold valueFibre ramification
  induction x using OnePoint.rec with
  | coe z =>
    rw [sphereRoots_count,sphereRoots_count,le_rootMultiplicity_iff F.W_ne,F.W_eq_wr t,
      wronskian]
    have h := (F.fibrePoly t).pow_rootMultiplicity_dvd z
    have hd := pow_sub_one_dvd_derivative_of_pow_dvd h
    have hp := dvd_trans (pow_dvd_pow (X - C z) (Nat.sub_le _ 1)) h
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hp _)
  | infty =>
    rw [sphereRoots_infty,sphereRoots_infty]
    have hq : F.Q.natDegree ≤ F.degree := le_max_right _ _
    have := F.W_degree_fibre t
    omega

theorem cornerFibre_ramification (D : Finset ℂ) (x : SphereC) :
    (F.cornerFibre D).count x - 1 ≤ F.ramification.count x := by
  by_cases hx : x ∈ F.cornerFibre D
  · obtain ⟨t,ht,he⟩ := (F.mem_cornerFibre D x).mp hx
    rw [F.cornerFibre_count ht he]
    exact F.valueFibre_ramification t x
  · rw [Multiset.count_eq_zero_of_notMem hx]
    simp

theorem total_ramification_bound (D : Finset ℂ) :
    ∑ x ∈ (F.cornerFibre D).toFinset, ((F.cornerFibre D).count x - 1) ≤ 2 * F.degree - 2 := by
  let S := (F.cornerFibre D).toFinset ∪ F.ramification.toFinset
  calc
    _ ≤ ∑ x ∈ (F.cornerFibre D).toFinset, F.ramification.count x :=
      Finset.sum_le_sum (fun x _ => F.cornerFibre_ramification D x)
    _ ≤ ∑ x ∈ S, F.ramification.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (by intros; omega)
    _ = F.ramification.card :=
      Multiset.sum_count_eq_card (fun x hx =>
        Finset.mem_union.mpr (.inr (Multiset.mem_toFinset.mpr hx)))
    _ = _ := F.ramification_card

theorem mem_branchSet (D : Finset ℂ) (x : SphereC) :
    x ∈ F.branchSet D ↔ Odd ((F.cornerFibre D).count x) := by
  rw [branchSet,Finset.mem_filter,Multiset.mem_toFinset,← Multiset.count_pos]
  exact ⟨And.right,fun hx => ⟨by rw [Nat.odd_iff] at hx; omega,hx⟩⟩

/-- Number of pairs that cancel upon passing to the square-free branch
divisor. Each point of multiplicity e contributes ⌊e/2⌋. -/
def cornerPairs (D : Finset ℂ) : ℕ :=
  ∑ x ∈ (F.cornerFibre D).toFinset, (F.cornerFibre D).count x / 2

theorem cornerPairs_bound (D : Finset ℂ) : F.cornerPairs D ≤ 2 * F.degree - 2 := by
  refine le_trans (Finset.sum_le_sum ?_) (F.total_ramification_bound D)
  intro x _
  omega

theorem branch_count {D : Finset ℂ} (hD : D.card = 4) :
    (F.branchSet D).card + 2 * F.cornerPairs D = 4 * F.degree := by
  rw [branchSet,cornerPairs,Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib,
      ← F.cornerFibre_card hD,← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [Nat.odd_iff]
  split <;> omega

/-- For four distinct finite targets the number of odd preimages equals
2g+2 for an integer 1 ≤ g ≤ 2d−1. No regular-value assumption is needed. -/
theorem branch_genus {D : Finset ℂ} (hD : D.card = 4) :
    (F.branchSet D).card = 2 * F.branchGenus D + 2 ∧
    1 ≤ F.branchGenus D ∧ F.branchGenus D ≤ 2 * F.degree - 1 := by
  have hd : 0 < F.degree := F.pos
  have hp := F.cornerPairs_bound D
  have hc := F.branch_count hD
  unfold branchGenus
  omega

theorem exists_branch_genus {D : Finset ℂ} (hD : D.card = 4) :
    ∃ g : ℕ, (F.branchSet D).card = 2 * g + 2 ∧ 1 ≤ g ∧ g ≤ 2 * F.degree - 1 :=
  ⟨F.branchGenus D,F.branch_genus hD⟩

/-- Every marked point consumes at least one pair, except possibly when
it is a branch point belonging to the endpoint set E. -/
theorem alternation_count {D : Finset ℂ} {A E : Finset SphereC}
    (hA : ∀ x ∈ A, x ∈ F.cornerFibre D)
    (he : ∀ x ∈ A, x ∉ E → Even ((F.cornerFibre D).count x)) :
    A.card ≤ F.cornerPairs D + (F.branchSet D ∩ E).card := by
  let S := A \ (F.branchSet D ∩ E)
  have hs : S ⊆ (F.cornerFibre D).toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr (hA x (Finset.mem_sdiff.mp hx).1)
  have hd : ∀ x ∈ S, 1 ≤ (F.cornerFibre D).count x / 2 := by
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    have hc := Multiset.count_pos.mpr (hA x ha)
    have hodd : ¬ Odd ((F.cornerFibre D).count x) := by
      intro ho
      apply hb
      refine Finset.mem_inter.mpr ⟨(F.mem_branchSet D x).mpr ho,?_⟩
      by_contra hn
      exact (Nat.not_odd_iff_even.mpr (he x ha hn)) ho
    rw [Nat.not_odd_iff] at hodd
    omega
  have hp : S.card ≤ F.cornerPairs D := by
    calc
      _ = ∑ _x ∈ S, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ S, (F.cornerFibre D).count x / 2 := Finset.sum_le_sum hd
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hp _)

/-- Bound for an alternant of a fraction of actual degree d, in the
approximation problem of degree n. The second inequality counts branch
points among the endpoints. -/
theorem alternation_genus {D : Finset ℂ} (hD : D.card = 4)
    {A E : Finset SphereC} {m n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 2*m)
    (hA : ∀ x ∈ A, x ∈ F.cornerFibre D)
    (he : ∀ x ∈ A, x ∉ E → Even ((F.cornerFibre D).count x)) :
    F.branchGenus D + (n - F.degree) + 3 ≤ 2*m ∧
    4 + 2*(n - F.degree) ≤ (F.branchSet D ∩ E).card := by
  have h := F.alternation_count hA he
  have hl := F.branch_count hD
  have hg := (F.branch_genus hD).1
  have h₁ := Finset.card_le_card (Finset.inter_subset_left (s₁ := F.branchSet D) (s₂ := E))
  have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := F.branchSet D) (s₂ := E))
  omega

theorem four_band_genus {D : Finset ℂ} (hD : D.card = 4)
    {A E : Finset SphereC} {n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 8)
    (hA : ∀ x ∈ A, x ∈ F.cornerFibre D)
    (he : ∀ x ∈ A, x ∉ E → Even ((F.cornerFibre D).count x)) :
    F.branchGenus D ≤ 5 := by
  have h := (F.alternation_genus hD (m := 4) hn hc hm hA he).1
  omega

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.cornerFibre_card
#print axioms PolygonLift.RealFraction.total_ramification_bound
#print axioms PolygonLift.RealFraction.branch_genus
#print axioms PolygonLift.RealFraction.alternation_genus
#print axioms PolygonLift.RealFraction.four_band_genus
