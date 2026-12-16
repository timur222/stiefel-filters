module
public import SquareTopology
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Set Filter Topology
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction

namespace SqChart
def dir (a : ℝ) : ℂ := a + (↑(1 - |a|) : ℂ) * Complex.I
def param (u : ModelSq) : ℝ := 2 * u.1.val - 1
def num (u : ModelSq) : ℂ := u.2.val * dir (param u)
def den (u : ModelSq) : ℂ := ↑(1 - u.2.val)

private theorem num_top (u : ModelSq) (h : den u = 0) : num u ≠ 0 := by
  have he : u.2.val = 1 := (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)).symm
  simp only [num, he, Complex.ofReal_one, one_mul]
  intro hz
  have ha : param u = 0 := by simpa [dir] using congrArg Complex.re hz
  simpa [dir,ha] using congrArg Complex.im hz

end SqChart
open SqChart

/-- An elementary topological chart. Its two horizontal edges are sent
to zero and infinity, and the other edges to the two real rays. -/
def squareSphere : C(ModelSq, SphereC) :=
  ⟨fun u => fraction (num u) (den u), by
    have hn : Continuous num := by unfold num dir param; fun_prop
    have hd : Continuous den := by unfold den; fun_prop
    rw [continuous_iff_continuousAt]
    intro u
    by_cases h : den u = 0
    · have hh := num_top u h
      have hc := OnePoint.continuous_coe.continuousAt.comp
        (hd.continuousAt.div hn.continuousAt hh)
      apply (sphereInv.continuous.continuousAt.comp hc).congr
      filter_upwards [hn.continuousAt.eventually_ne hh] with v hv
      exact (fraction_swap hv).symm
    · apply (OnePoint.continuous_coe.continuousAt.comp
        (hn.continuousAt.div hd.continuousAt h)).congr
      filter_upwards [hd.continuousAt.eventually_ne h] with v hv
      exact (fraction_of_ne hv).symm⟩

private def rad (u : ModelSq) := u.2.val / (1 - u.2.val)
private def imagePt (u : ModelSq) : ℂ := rad u * dir (param u)

private theorem top_eq (u : ModelSq) (h : u.2.val = 1) : squareSphere u = ∞ := by
  change fraction _ _ = _
  simp [fraction, den, h]

private theorem finite_eq (u : ModelSq) (h : u.2.val < 1) :
    squareSphere u = (↑(imagePt u) : SphereC) := by
  have h0 : den u ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr h).ne'
  change fraction _ _ = _
  rw [fraction_of_ne h0]
  simp only [imagePt,rad,num,den,Complex.ofReal_div,div_mul_eq_mul_div]

private theorem im_pt (u : ModelSq) :
    (imagePt u).im = rad u * (1 - |param u|) := by simp [imagePt, dir]
private theorem re_pt (u : ModelSq) :
    (imagePt u).re = rad u * param u := by simp [imagePt, dir]

private theorem recover (u : ModelSq) (h : u.2.val < 1) :
    |(imagePt u).re| + (imagePt u).im = rad u := by
  have h0 : 0 ≤ rad u := div_nonneg u.2.property.1 (sub_pos.mpr h).le
  rw [im_pt,re_pt,abs_mul,abs_of_nonneg h0]
  ring

theorem square_upper : ∀ u ∈ modelInt, 0 < sphereHeight (squareSphere u) := by
  rintro u ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  have h1 : 0 < rad u := div_pos hy0 (sub_pos.mpr hy1)
  have h2 : |param u| < 1 := abs_lt.mpr (by unfold param; constructor <;> linarith)
  rw [finite_eq _ hy1,sphereHeight_coe,im_pt]
  exact div_pos (div_pos (mul_pos h1 (sub_pos.mpr h2)) (by positivity)) (by positivity)

theorem square_single : ∀ u ∈ modelInt, ∀ v, squareSphere u = squareSphere v → u = v := by
  intro u hu v he
  have hy := hu.2.2
  rw [finite_eq _ hy] at he
  rcases lt_or_eq_of_le v.2.property.2 with hv|hv
  · rw [finite_eq _ hv, OnePoint.coe_eq_coe] at he
    have hr := recover u hy
    rw [he, recover v hv] at hr
    have ha := congrArg Complex.re he
    rw [re_pt,re_pt,hr] at ha
    have hpos : 0 < rad u := div_pos hu.2.1 (sub_pos.mpr hy)
    have hx := mul_left_cancel₀ hpos.ne' ha
    unfold param at hx
    unfold rad at hr
    have hh := (div_eq_div_iff (sub_pos.mpr hy).ne' (sub_pos.mpr hv).ne').mp hr.symm
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  · rw [top_eq _ hv] at he
    exact (OnePoint.coe_ne_infty _ he).elim

private theorem reach (z : ℂ) (hz : 0 ≤ z.im) :
    ∃ u, squareSphere u = (↑z : SphereC) := by
  let r := |z.re| + z.im
  have hr : 0 ≤ r := add_nonneg (abs_nonneg _) hz
  have h1 : 0 < 1 + r := by positivity
  have h2 : r / (1 + r) < 1 := (div_lt_iff₀ h1).mpr (by linarith)
  have he : |z.re| ≤ r := le_add_of_nonneg_right hz
  rcases hr.eq_or_lt with h|h
  · have h0 : z.re = 0 := abs_nonpos_iff.mp (he.trans h.ge)
    have hi : z.im = 0 := by unfold r at h; rw [h0,abs_zero,zero_add] at h; exact h.symm
    refine ⟨(0,0), ?_⟩
    have hz0 : z = 0 := Complex.ext h0 hi
    rw [finite_eq _ zero_lt_one, hz0]
    simp [imagePt,rad]
  have hb : |z.re / r| ≤ 1 := by rw [abs_div,abs_of_pos h]; exact (div_le_one h).mpr he
  obtain ⟨ha,hb'⟩ := abs_le.mp hb
  let u : ModelSq := (⟨(z.re / r + 1)/2, by constructor <;> linarith⟩,
    ⟨r / (1 + r), div_nonneg hr h1.le, h2.le⟩)
  have hp : param u = z.re / r := by unfold param u; dsimp; ring
  have hrad : rad u = r := by
    change (r / (1 + r)) / (1 - r / (1 + r)) = r
    rw [div_eq_iff (sub_pos.mpr h2).ne']
    field_simp
    ring
  refine ⟨u, ?_⟩
  rw [finite_eq _ h2, OnePoint.coe_eq_coe]
  apply Complex.ext
  · rw [re_pt,hp,hrad,mul_div_cancel₀ _ h.ne']
  · rw [im_pt,hp,hrad,abs_div,abs_of_pos h,mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
    unfold r
    ring

theorem square_total : ∀ t : SphereC, ∃ u : ModelSq,
    squareSphere u = t ∨ sphereConj (squareSphere u) = t := by
  intro t
  induction t using OnePoint.rec with
  | infty => exact ⟨(0,1), Or.inl (top_eq _ rfl)⟩
  | coe z =>
    rcases le_total 0 z.im with h|h
    · obtain ⟨u,hu⟩ := reach z h
      exact ⟨u, Or.inl hu⟩
    · obtain ⟨u,hu⟩ := reach (conj z) (by simp [h])
      exact ⟨u, Or.inr (by simp [hu])⟩

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.square_single
#print axioms PolygonLift.RealFraction.square_total
