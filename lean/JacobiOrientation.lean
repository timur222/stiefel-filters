module
public import EllipticCorners
public import JacobiPresentation

/-! # Orientation for positive real corner data

For the normalized Jacobi cell, the value at 1/4 is a positive real number.
We derive the sign of the complex derivative at zero from this boundary
normalization. A short positive imaginary segment then rules out the
opposite rectangle in the elliptic presentation.
-/

@[expose] public section
open Complex Topology Set Filter
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift
open RealFraction
namespace Theta

private def valAt (τ s z : ℂ) : ℂ := -s * num τ z / den τ z

private theorem cell_eq_val {τ s z : ℂ} (hd : den τ z ≠ 0) :
    cell τ s z = ↑(valAt τ s z) :=
  fraction_of_ne hd

private theorem no_real_pole {τ : ℂ} (ht : 0 < τ.im) (x : ℝ) :
    den τ x ≠ 0 := by
  intro hd
  obtain ⟨m,n,e⟩ := (denominator_zero_iff ht x).mp hd
  have he := congrArg Complex.im e
  simp [mul_im] at he
  have hz : (0:ℝ) = 1 + 2*n := by
    apply mul_left_cancel₀ ht.ne'
    linarith
  have : (0:ℤ) = 1 + 2*n := by exact_mod_cast hz
  omega

private theorem val_real {τ s : ℂ} (ht : conj τ = -τ) (hr : conj s = s) (x : ℝ) :
    (valAt τ s x).im = 0 := by
  have e : conj (valAt τ s x) = valAt τ s x := by
    unfold valAt
    rw [map_div₀,map_mul,map_neg,hr,← num_conj ht,← den_conj ht,conj_ofReal]
  have hi := congrArg Complex.im e
  rw [conj_im] at hi
  linarith

private theorem val_zero (τ s : ℂ) : valAt τ s 0 = 0 := by
  simp [valAt,num_zero τ]

private theorem val_derivative {τ s : ℂ} (ht : 0 < τ.im) (hs : s ≠ 0) :
    ∃ d : ℂ, HasDerivAt (valAt τ s) d 0 ∧ d ≠ 0 := by
  have hN := (num_analytic ht 0).differentiableAt.hasDerivAt
  have hD := (den_analytic ht 0).differentiableAt.hasDerivAt
  have hd : den τ 0 ≠ 0 := no_common_zero ht 0 (num_zero τ)
  have hn : deriv (num τ) 0 ≠ 0 := numerator_simple ht (num_zero τ)
  refine ⟨_,(hN.const_mul (-s)).div hD hd,?_⟩
  rw [num_zero τ,mul_zero,zero_mul,sub_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hn) hd) (pow_ne_zero _ hd)

private theorem val_real_positive {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/4)) :
    0 < (valAt (I*h) (cornerScale (I*h) a) x).re := by
  let τ : ℂ := I*h
  let s := cornerScale τ a
  have ht : 0 < τ.im := by simpa [τ] using hh
  obtain ⟨hs,hr,_⟩ := corner_normalization hh ha.ne'
  have cont : Continuous (fun t : ℝ => (valAt τ s t).re) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt (valAt τ s) (↑t) :=
      (continuousAt_const.mul (num_analytic ht _).continuousAt).div
        (den_analytic ht _).continuousAt (no_real_pole ht t)
    exact continuous_re.continuousAt.comp (hc.comp continuous_ofReal.continuousAt)
  have endpoint : 0 < (valAt τ s ((1/4:ℝ):ℂ)).re := by
    have he : cell τ s ((1/4:ℝ):ℂ) = ↑(a:ℂ) := by
      push_cast
      exact (cell_corners ht a).1
    rw [cell_eq_val (no_real_pole ht _)] at he
    rwa [OnePoint.coe_injective he,ofReal_re]
  by_contra! hle
  obtain ⟨t,tm,hz⟩ := isPreconnected_Ioc.intermediate_value hx
    (show (1/4:ℝ) ∈ Ioc 0 (1/4) from ⟨by norm_num,le_rfl⟩) cont.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hle,endpoint.le⟩)
  have he : valAt τ s t = 0 :=
    Complex.ext hz (val_real (by simp [τ]) hr t)
  have same : cell τ s t = cell τ s ((0:ℝ):ℂ) := by
    rw [cell_eq_val (no_real_pole ht t),cell_eq_val (no_real_pole ht 0),he,ofReal_zero,val_zero τ]
  have in_box (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1/4) :
      (u:ℂ) ∈ EllipticData.box h := by
    simp only [EllipticData.box,mem_ofPred_eq,mem_Icc,ofReal_re,ofReal_im]
    exact ⟨⟨by linarith,hv⟩,le_rfl,by positivity⟩
  have eq := (jacobi_data hh hs hr).box_inj (in_box t tm.1.le tm.2)
    (in_box 0 le_rfl (by norm_num)) same
  exact tm.1.ne' (Complex.ofReal_injective eq)

private theorem tends_along (w : ℂ) (hw : w ≠ 0) :
    Tendsto (fun x : ℝ => w*x) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun x : ℝ => w*x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero hw (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))

/-- The nonzero derivative is a limit of strictly positive real quotients.
This fixes its sign without evaluating a derivative of a theta series. -/
private theorem derivative_positive {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (hne : d ≠ 0) (h0 : f 0 = 0)
    (hr : ∀ x : ℝ, (f x).im = 0) (hp : ∀ x ∈ Ioc (0:ℝ) (1/4), 0 < (f x).re) :
    0 < d.re := by
  have ht : Tendsto (fun x : ℝ => f x / (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    simpa [Function.comp_def,slope_def_field,h0] using
      (hasDerivAt_iff_tendsto_slope.mp hd).comp (tends_along 1 one_ne_zero)
  have hi : d.im = 0 := by
    have hc := (continuous_im.tendsto d).comp ht
    symm
    simpa [Function.comp_def,hr] using hc
  have hn : 0 ≤ d.re := by
    apply ge_of_tendsto ((continuous_re.tendsto d).comp ht)
    have hsmall : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1/4 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin,hsmall] with x hx hq
    rw [Function.comp_apply,div_ofReal_re]
    exact (div_pos (hp x ⟨hx,hq.le⟩) hx).le
  exact lt_of_le_of_ne hn (fun h => hne (Complex.ext h.symm hi))

private theorem positive_imaginary {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (h0 : f 0 = 0) (hp : 0 < d.re) {h : ℝ} (hh : 0 < h) :
    ∃ y ∈ Ioo (0:ℝ) (h/2), 0 < (f (I*y)).im := by
  have ht : Tendsto (fun y : ℝ => f (I*y) / (I*y)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    simpa [Function.comp_def,slope_def_field,h0] using
      (hasDerivAt_iff_tendsto_slope.mp hd).comp (tends_along I I_ne_zero)
  have he := ((continuous_re.tendsto d).comp ht).eventually (lt_mem_nhds hp)
  have hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), y < h/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hh))
  obtain ⟨y,hy,hy',hq⟩ := (he.and ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from
    self_mem_nhdsWithin).and hsmall)).exists
  refine ⟨y,⟨hy',hq⟩,?_⟩
  change 0 < (f (I*y) / (I*y)).re at hy
  have heq : f (I*y) / (I*y) * (I*y) = f (I*y) :=
    div_mul_cancel₀ _ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy'.ne'))
  rw [← heq,mul_im]
  simpa [mul_re,mul_im] using mul_pos hy hy'

/-- For a positive inner corner the first rectangle already maps to the
upper half-plane. No sign choice remains in its two parametrizations. -/
theorem positive_rectangle {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    ∃ M : RectangleMap, M.width = 1/2 ∧ M.height = h/2 ∧
      (∀ p, M.S p = cell (I*h) (cornerScale (I*h) a) (position (1/2) (h/2) p-1/4)) ∧
      (∀ z, M.S₀ z = planeChart (cell (I*h) (cornerScale (I*h) a) (z-1/4))) := by
  let τ : ℂ := I*h
  let s := cornerScale τ a
  have ht : 0 < τ.im := by simpa [τ] using hh
  obtain ⟨hs,hr,_⟩ := corner_normalization hh ha.ne'
  obtain ⟨d,hd,hne⟩ := val_derivative ht hs
  have hdpos := derivative_positive hd hne (val_zero τ s)
    (val_real (by simp [τ]) hr) (fun _ hx => val_real_positive hh ha hx)
  obtain ⟨y,hy,hpos⟩ := positive_imaginary hd (val_zero τ s) hdpos hh
  have hpole : den τ (I*y) ≠ 0 := by
    intro he
    change 0 < (valAt τ s (I*y)).im at hpos
    simp [valAt,he] at hpos
  have height : 0 < sphereHeight (cell τ s (I*y)) := by
    rw [cell_eq_val hpole,height_pos]
    exact hpos
  obtain ⟨M,ε,he,hw,hb,hm,hm₀⟩ := exists_theta_rectangle hh hs hr
  rcases he with rfl|rfl
  · exact ⟨M,hw,hb,by simpa only [one_mul] using hm,by simpa only [one_mul] using hm₀⟩
  · have hc : I*y ∈ EllipticData.core h := by
      simp only [EllipticData.core,mem_ofPred_eq,mul_re,mul_im,I_re,I_im,ofReal_im,ofReal_re,
        zero_mul,one_mul,mul_zero,sub_zero,zero_add]
      exact ⟨by norm_num,hy⟩
    obtain ⟨p,hp⟩ := EllipticData.site_full hh (I*y)
      ⟨Ioo_subset_Icc_self hc.1,Ioo_subset_Icc_self hc.2⟩
    have hu := M.upper p ((EllipticData.site_core hh p).mp (hp.symm ▸ hc))
    have hcj : -(I*y) = conj (I*y) := by simp
    rw [hm,neg_one_mul] at hu
    change 0 < sphereHeight (cell τ s (-EllipticData.site h p)) at hu
    rw [hp,hcj,cell_conj (by simp [τ]) hr,sphereHeight_neg] at hu
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr height.le)) hu)

end Theta
namespace RealFraction
open Theta

/-- Positive inner corner data give the Jacobi presentation with ε = 1. -/
theorem jacobi_orientation (F : RealFraction) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    ∃ M : RectangleMap, F.JacobiPresentation M h (cornerScale (I*h) a) 1 := by
  obtain ⟨M,hw,hb,hm,hm₀⟩ := positive_rectangle hh ha
  have hr := (corner_normalization hh ha.ne').2.1
  exact ⟨M,F.presentation_of_rectangle M hr hw hb
    (by simpa only [one_mul] using hm) (by simpa only [one_mul] using hm₀)⟩

end RealFraction
end PolygonLift
#print axioms PolygonLift.Theta.positive_rectangle
#print axioms PolygonLift.RealFraction.jacobi_orientation
