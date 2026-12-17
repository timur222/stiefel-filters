module
public import BranchGenus
public import Mathlib.Topology.Order.LocalExtr

/-! A real extremum has even multiplicity in its fibre. This supplies
the local parity input for the alternation bound on the branch genus. -/
@[expose] public section
open Polynomial Complex Filter Topology
open scoped OnePoint ComplexConjugate Classical
noncomputable section
namespace PolygonLift.RealFraction
variable (F : RealFraction)

/-- On the real line away from poles this is the rational function itself. -/
def realValue (x : ℝ) : ℝ := (F.P.eval (x:ℂ) / F.Q.eval (x:ℂ)).re

private lemma even_of_nonnegative {x : ℝ} {k : ℕ} {g : ℝ → ℝ}
    (hc : ContinuousAt g x) (hg : g x ≠ 0)
    (hh : ∀ᶠ y in 𝓝 x, 0 ≤ (y-x)^k * g y) : Even k := by
  by_contra he
  have ho : Odd k := Nat.not_even_iff_odd.mp he
  rcases lt_or_gt_of_ne hg with hn | hp
  · have hs : ∀ᶠ y in 𝓝 x, g y < 0 := hc.eventually (gt_mem_nhds hn)
    obtain ⟨y,⟨hy,hy'⟩,hxy⟩ := ((hh.and hs).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi x)) |>.and self_mem_nhdsWithin).exists
    exact (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hxy) k) hy').not_ge hy
  · have hs : ∀ᶠ y in 𝓝 x, 0 < g y := hc.eventually (lt_mem_nhds hp)
    obtain ⟨y,⟨hy,hy'⟩,hyx⟩ := ((hh.and hs).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio x)) |>.and self_mem_nhdsWithin).exists
    exact (mul_neg_of_neg_of_pos (ho.pow_neg (sub_neg.mpr hyx)) hy').not_ge hy

theorem even_of_real_extremum {x : ℝ} {k : ℕ} {f g : ℝ → ℝ}
    (hf : IsLocalExtr f x) (hc : ContinuousAt g x) (hg : g x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, f y - f x = (y-x)^k * g y) : Even k := by
  rcases hf with h | h
  · refine even_of_nonnegative hc hg ?_
    filter_upwards [he,h] with y hy hy'
    rw [← hy]
    exact sub_nonneg.mpr hy'
  · refine even_of_nonnegative (g := fun y => -g y) hc.neg (neg_ne_zero.mpr hg) ?_
    filter_upwards [he,h] with y hy hy'
    rw [mul_neg,← hy]
    exact neg_nonneg.mpr (sub_nonpos.mpr hy')

private lemma eval_conj {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) (x : ℝ) :
    conj (p.eval (x:ℂ)) = p.eval (x:ℂ) := by
  simpa only [← eval_map,hp,conj_ofReal] using
    (eval₂_at_apply (p := p) (starRingEnd ℂ) (x:ℂ)).symm

/-- At a real finite preimage of a finite value the leading unit of the
fibre equation is a nonvanishing continuous real factor. -/
theorem real_fibre_factor {x : ℝ} {t : ℂ} (hx : F.R ↑(x:ℂ) = ↑t) :
    ∃ g : ℝ → ℝ, ContinuousAt g x ∧ g x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, F.realValue y - F.realValue x =
        (y-x)^((F.fibrePoly t).rootMultiplicity (x:ℂ)) * g y := by
  have hn : F.Q.eval (x:ℂ) ≠ 0 := by
    intro h
    change fraction (F.P.eval (x:ℂ)) (F.Q.eval (x:ℂ)) = ↑t at hx
    simp [fraction,h] at hx
  have ht : F.P.eval (x:ℂ) / F.Q.eval (x:ℂ) = t := by
    change fraction (F.P.eval (x:ℂ)) (F.Q.eval (x:ℂ)) = ↑t at hx
    rwa [fraction_of_ne hn,OnePoint.coe_eq_coe] at hx
  have htr : conj t = t := by
    rw [← ht,map_div₀,eval_conj F.realP,eval_conj F.realQ]
  let k := (F.fibrePoly t).rootMultiplicity (x:ℂ)
  obtain ⟨q,hq,hq'⟩ := (F.fibrePoly t).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (F.fibrePoly_ne t) (x:ℂ)
  have hreal : (F.fibrePoly t).map (starRingEnd ℂ) = F.fibrePoly t := by
    rw [fibrePoly,Polynomial.map_sub,Polynomial.map_mul,map_C,F.realP,F.realQ,htr]
  have hqr : q.map (starRingEnd ℂ) = q := by
    have hr := (congrArg (Polynomial.map (starRingEnd ℂ)) hq).symm.trans (hreal.trans hq)
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,conj_ofReal] at hr
    exact mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero (x:ℂ))) hr
  have hq0 : q.eval (x:ℂ) ≠ 0 := fun h => hq' (dvd_iff_isRoot.mpr h)
  let u := fun y : ℝ => q.eval (y:ℂ) / F.Q.eval (y:ℂ)
  have hgu : conj (u x) = u x := by
    unfold u
    rw [map_div₀,eval_conj hqr,eval_conj F.realQ]
  have hgi := congrArg Complex.im hgu
  rw [conj_im] at hgi
  have hc : ContinuousAt (fun y : ℝ => F.Q.eval (y:ℂ)) x :=
    F.Q.continuousAt.comp continuous_ofReal.continuousAt
  have hu : ContinuousAt u x :=
    (q.continuousAt.comp continuous_ofReal.continuousAt).div hc hn
  refine ⟨fun y => (u y).re,continuous_re.continuousAt.comp hu,?_,?_⟩
  · intro h
    exact div_ne_zero hq0 hn (Complex.ext h (by rw [zero_im]; linarith))
  · filter_upwards [hc.eventually_ne hn] with y hy
    have H := congrArg (fun p : ℂ[X] => p.eval (y:ℂ)) hq
    simp only [fibrePoly,eval_sub,eval_mul,eval_C,eval_pow,eval_X] at H
    change F.P.eval (y:ℂ) - t * F.Q.eval (y:ℂ) = ((y:ℂ) - x)^k * q.eval (y:ℂ) at H
    have he : F.P.eval (y:ℂ) / F.Q.eval (y:ℂ) - t = ((y-x:ℝ):ℂ)^k * u y := by
      unfold u
      rw [ofReal_sub,← mul_div_assoc,← H]
      field_simp
    unfold realValue
    rw [ht,← sub_re,he,← ofReal_pow,re_ofReal_mul]

theorem corner_even {D : Finset ℂ} {x : ℝ} (hx : ↑(x:ℂ) ∈ F.cornerFibre D)
    (he : IsLocalExtr F.realValue x) : Even ((F.cornerFibre D).count ↑(x:ℂ)) := by
  obtain ⟨t,ht,hr⟩ := (F.mem_cornerFibre D ↑(x:ℂ)).mp hx
  obtain ⟨g,hg,hg',he'⟩ := F.real_fibre_factor hr
  rw [F.cornerFibre_count ht hr,valueFibre,sphereRoots_count]
  exact even_of_real_extremum he hg hg' he'

def realSphere : ℝ ↪ SphereC :=
  ⟨fun x => ↑(x:ℂ),OnePoint.coe_injective.comp ofReal_injective⟩

/-- Alternation estimate for real marked points. Only the extremum
condition is needed away from the endpoints. -/
theorem alternation_genus_of_extrema {D : Finset ℂ} (hD : D.card = 4)
    {A E : Finset ℝ} {m n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 2*m)
    (hA : ∀ x ∈ A, ↑(x:ℂ) ∈ F.cornerFibre D)
    (he : ∀ x ∈ A, x ∉ E → IsLocalExtr F.realValue x) :
    F.branchGenus D + (n - F.degree) + 3 ≤ 2*m ∧
    4 + 2*(n - F.degree) ≤ (F.branchSet D ∩ E.map realSphere).card := by
  refine F.alternation_genus hD (A := A.map realSphere) hn
    (by simpa using hc) (by simpa using hm) ?_ ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact hA x hx
  · intro z hz hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact F.corner_even (hA x hx) (he x hx (fun h => hne (Finset.mem_map.mpr ⟨x,h,rfl⟩)))

theorem four_band_genus_of_extrema {D : Finset ℂ} (hD : D.card = 4)
    {A E : Finset ℝ} {n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 8)
    (hA : ∀ x ∈ A, ↑(x:ℂ) ∈ F.cornerFibre D)
    (he : ∀ x ∈ A, x ∉ E → IsLocalExtr F.realValue x) :
    F.branchGenus D ≤ 5 := by
  have h := (F.alternation_genus_of_extrema hD (m := 4) hn hc hm hA he).1
  omega

/-- Four tolerance limits for the two target values 1 and −1. -/
def toleranceCorners (μ : ℝ) : Finset ℂ :=
  {((1-μ:ℝ):ℂ),((1+μ:ℝ):ℂ),((-1-μ:ℝ):ℂ),((-1+μ:ℝ):ℂ)}

theorem toleranceCorners_card {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1) :
    (toleranceCorners μ).card = 4 := by
  unfold toleranceCorners
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_singleton]
  all_goals simp only [Finset.mem_insert,Finset.mem_singleton,ofReal_inj,not_or]
  all_goals repeat' first | constructor | linarith

theorem mem_tolerance_fibre {x c μ : ℝ} (hn : F.Q.eval (x:ℂ) ≠ 0)
    (hc : c = 1 ∨ c = -1) (he : |F.realValue x - c| = μ) :
    ↑(x:ℂ) ∈ F.cornerFibre (toleranceCorners μ) := by
  refine (F.mem_cornerFibre _ _).mpr ⟨(F.realValue x:ℂ),?_,?_⟩
  · simp only [toleranceCorners,Finset.mem_insert,Finset.mem_singleton,ofReal_inj]
    rcases le_total 0 (F.realValue x - c) with h | h
    all_goals first | rw [abs_of_nonneg h] at he | rw [abs_of_nonpos h] at he
    all_goals rcases hc with rfl | rfl
    all_goals first | left;linarith | right;left;linarith | right;right;left;linarith |
      right;right;right;linarith
  · change fraction (F.P.eval (x:ℂ)) (F.Q.eval (x:ℂ)) = _
    rw [fraction_of_ne hn,OnePoint.coe_eq_coe]
    have hu : conj (F.P.eval (x:ℂ) / F.Q.eval (x:ℂ)) =
        F.P.eval (x:ℂ) / F.Q.eval (x:ℂ) := by
      rw [map_div₀,eval_conj F.realP,eval_conj F.realQ]
    have hi := congrArg Complex.im hu
    rw [conj_im] at hi
    exact Complex.ext rfl (by rw [ofReal_im]; linarith)

theorem extremum_of_tolerance {f : ℝ → ℝ} {x c μ : ℝ} (he : |f x - c| = μ)
    (h : ∀ᶠ y in 𝓝 x, |f y - c| ≤ μ) : IsLocalExtr f x := by
  rcases le_total 0 (f x - c) with hx | hx
  · rw [abs_of_nonneg hx] at he
    right
    filter_upwards [h] with y hy
    have := (abs_le.mp hy).2
    linarith
  · rw [abs_of_nonpos hx] at he
    left
    filter_upwards [h] with y hy
    have := (abs_le.mp hy).1
    linarith

/-- Real points attaining the tolerance on constant-target bands.
E contains the endpoints. All other marked points are locally in a band. -/
def ToleranceContacts (A E : Finset ℝ) (μ : ℝ) : Prop :=
  ∀ x ∈ A, F.Q.eval (x:ℂ) ≠ 0 ∧ ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
    |F.realValue x - c| = μ ∧ (x ∉ E → ∀ᶠ y in 𝓝 x, |F.realValue y - c| ≤ μ)

theorem genus_of_tolerance {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1)
    {A E : Finset ℝ} {m n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 2*m)
    (hA : F.ToleranceContacts A E μ) :
    F.branchGenus (toleranceCorners μ) + (n - F.degree) + 3 ≤ 2*m ∧
    4 + 2*(n - F.degree) ≤ (F.branchSet (toleranceCorners μ) ∩ E.map realSphere).card := by
  refine F.alternation_genus_of_extrema (toleranceCorners_card hμ h1) hn hc hm ?_ ?_
  · intro x hx
    obtain ⟨hn',c,hc',he,_⟩ := hA x hx
    exact F.mem_tolerance_fibre hn' hc' he
  · intro x hx hne
    obtain ⟨_,c,_,he,h⟩ := hA x hx
    exact extremum_of_tolerance he (h hne)

theorem four_band_genus_of_tolerance {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1)
    {A E : Finset ℝ} {n : ℕ} (hn : F.degree ≤ n)
    (hc : n + F.degree + 2 ≤ A.card) (hm : E.card ≤ 8)
    (hA : F.ToleranceContacts A E μ) :
    F.branchGenus (toleranceCorners μ) ≤ 5 := by
  have h := (F.genus_of_tolerance hμ h1 (m := 4) hn hc hm hA).1
  omega

/-- Version directly in terms of m closed intervals. The target values are
constant on each interval. A is any set of sufficiently many distinct
contacts, in particular the points of an alternant. -/
theorem genus_of_bands {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1)
    {A : Finset ℝ} {m n : ℕ} (hn : F.degree ≤ n) (hc : n + F.degree + 2 ≤ A.card)
    (l r c : Fin m → ℝ) (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      F.Q.eval (x:ℂ) ≠ 0 ∧ |F.realValue x - c i| ≤ μ)
    (hA : ∀ x ∈ A, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |F.realValue x - c i| = μ) :
    F.branchGenus (toleranceCorners μ) + (n - F.degree) + 3 ≤ 2*m := by
  let E := Finset.univ.image l ∪ Finset.univ.image r
  have hm : E.card ≤ 2*m := by
    refine le_trans (Finset.card_union_le _ _) (le_trans
      (Nat.add_le_add (Finset.card_image_le (f := l)) (Finset.card_image_le (f := r))) ?_)
    simp [two_mul]
  have H : F.ToleranceContacts A E μ := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hA x hx
    refine ⟨(hb i x hi).1,c i,hs i,he,?_⟩
    intro hn'
    have hxl : l i < x := lt_of_le_of_ne hi.1 (fun h => hn'
      (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩))))
    have hxr : x < r i := lt_of_le_of_ne hi.2 (fun h => hn'
      (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩))))
    filter_upwards [Icc_mem_nhds hxl hxr] with y hy
    exact (hb i y hy).2
  exact (F.genus_of_tolerance hμ h1 hn hc hm H).1

theorem genus_of_four_intervals {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1)
    {A : Finset ℝ} {n : ℕ} (hn : F.degree ≤ n) (hc : n + F.degree + 2 ≤ A.card)
    (l r c : Fin 4 → ℝ) (hs : ∀ i, c i = 1 ∨ c i = -1)
    (hb : ∀ i, ∀ x ∈ Set.Icc (l i) (r i),
      F.Q.eval (x:ℂ) ≠ 0 ∧ |F.realValue x - c i| ≤ μ)
    (hA : ∀ x ∈ A, ∃ i, x ∈ Set.Icc (l i) (r i) ∧ |F.realValue x - c i| = μ) :
    F.branchGenus (toleranceCorners μ) ≤ 5 := by
  have h := F.genus_of_bands hμ h1 hn hc l r c hs hb hA
  omega

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.real_fibre_factor
#print axioms PolygonLift.RealFraction.corner_even
#print axioms PolygonLift.RealFraction.alternation_genus_of_extrema
#print axioms PolygonLift.RealFraction.four_band_genus_of_extrema
#print axioms PolygonLift.RealFraction.genus_of_tolerance
#print axioms PolygonLift.RealFraction.four_band_genus_of_tolerance
#print axioms PolygonLift.RealFraction.genus_of_bands
#print axioms PolygonLift.RealFraction.genus_of_four_intervals
