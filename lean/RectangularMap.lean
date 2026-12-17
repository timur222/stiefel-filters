module
public import RectangularDomain

/-! The restriction to one of the opposite quarter-period rectangles is
a conformal map onto the upper half-plane with its marked boundary.
The sign is fixed by the image of the centre. -/
@[expose] public section
open Set Topology Filter Complex
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction.EllipticData
variable {f : ℂ → SphereC} {h : ℝ} (hf : EllipticData f h)

def site (h : ℝ) (p : ModelSq) : ℂ := position (1/2) (h/2) p - 1/4

private theorem site_re (h : ℝ) (p : ModelSq) : (site h p).re = (1/2)*p.1.val - 1/4 := by
  simp [site,position]

private theorem site_im (h : ℝ) (p : ModelSq) : (site h p).im = (h/2)*p.2.val := by
  simp [site,position]

theorem site_cont (h : ℝ) : Continuous (site h) := by
  have e : site h = fun p => ((1/2*p.1.val - 1/4:ℝ):ℂ) + ((h/2*p.2.val:ℝ):ℂ) * I := by
    funext p
    rw [← site_re, ← site_im, re_add_im]
  rw [e]
  fun_prop

theorem site_inj (hp : 0 < h) : Function.Injective (site h) := by
  intro p q eq
  have he := sub_left_inj.mp eq
  have hx : (1/2:ℝ) * p.1.val = (1/2) * q.1.val := congrArg Complex.re he
  have hy : (h/2) * p.2.val = (h/2) * q.2.val := congrArg Complex.im he
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0) hx))
    (Subtype.ext (mul_left_cancel₀ (by positivity : h/2 ≠ 0) hy))

theorem site_mem (hp : 0 < h) (p : ModelSq) : site h p ∈ box h := by
  have t := mul_le_mul_of_nonneg_left p.2.property.2 hp.le
  have b := mul_nonneg hp.le p.2.property.1
  simp only [box,mem_ofPred_eq,site_re,site_im,mem_Icc]
  constructor <;> constructor <;> linarith [p.1.property.1,p.1.property.2]

theorem site_core (hp : 0 < h) (p : ModelSq) : site h p ∈ core h ↔ p ∈ modelInt := by
  have hh : 0 < h/2 := by positivity
  simp only [core,modelInt,mem_ofPred_eq,site_re,site_im,mem_Ioo]
  constructor
  · rintro ⟨⟨l,r⟩,b,t⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · exact lt_of_mul_lt_mul_left (by linarith : h/2*0 < h/2*p.2.val) hh.le
    · exact lt_of_mul_lt_mul_left (by linarith : h/2*p.2.val < h/2*1) hh.le
  · rintro ⟨⟨l,r⟩,b,t⟩
    refine ⟨⟨by linarith, by linarith⟩, mul_pos hh b, ?_⟩
    linarith [mul_lt_mul_of_pos_left t hh]

theorem site_full (hp : 0 < h) : ∀ z ∈ box h, ∃ p, site h p = z := by
  rintro z ⟨⟨l,r⟩,b,t⟩
  have hh : 0 < h/2 := by positivity
  let x : GridUnit := ⟨2*(z.re+1/4), by constructor <;> linarith⟩
  let y : GridUnit := ⟨z.im/(h/2),div_nonneg b hh.le,(div_le_one hh).mpr t⟩
  refine ⟨(x,y),Complex.ext ?_ ?_⟩
  · rw [site_re]
    dsimp only [x]
    ring
  · rw [site_im]
    exact mul_div_cancel₀ z.im hh.ne'

private theorem open_core (h : ℝ) : IsOpen (core h) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem analytic_injection {S : Set ℂ} {g : ℂ → ℂ}
    (ho : IsOpen S) (hi : InjOn g S) (ha : AnalyticOnNhd ℂ g S)
    {z : ℂ} (hz : z ∈ S) : deriv g z ≠ 0 := by
  have hm : IsOpenMap (S.domRestrict g) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro w
    change 𝓝 (g w.val) ≤ Filter.map (g ∘ (Subtype.val : S → ℂ)) (𝓝 w)
    rw [← Filter.map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
    apply (ha _ w.property).eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro hc
    obtain ⟨u,⟨hu,he⟩,hne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((ho.eventually_mem w.property).and hc)).and (self_mem_nhdsWithin (s := {w.val}ᶜ))).exists
    exact hne (hi hu w.property he)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    ha.continuousOn hm ho
  exact (chart_conformal e (u := z) hz (ha z hz)).2.1

private def mid : ModelSq := (⟨1/2, by norm_num⟩,⟨1/2, by norm_num⟩)
private theorem mid_mem : mid ∈ modelInt := by
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  exact ⟨hp,hp⟩
private theorem neg_mid (h : ℝ) : -site h mid = conj (site h mid) := by
  apply Complex.ext
  · rw [neg_re,conj_re,site_re]
    dsimp only [mid]
    ring
  · rw [neg_im,conj_im]

include hf

private theorem finite_interior {z : ℂ} (hz : z ∈ core h) : f z ≠ ∞ := by
  intro e
  exact hf.core_off hz (e.symm ▸ sphereHeight_inf)

private theorem ordinary_val {z : ℂ} (hz : z ∈ core h) :
    (↑(planeChart (f z)) : SphereC) = f z := by
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (hf.finite_interior hz)
  rw [← hw,planeChart_coe]

private theorem ordinary_derivative {z : ℂ} (hz : z ∈ core h) :
    deriv (planeChart ∘ f) z ≠ 0 := by
  apply analytic_injection (open_core h) _ (fun _ hw => hf.analytic _ (hf.finite_interior hw)) hz
  intro v hv w hw e
  have sub : core h ⊆ box h := fun _ h' =>
    ⟨Ioo_subset_Icc_self h'.1,Ioo_subset_Icc_self h'.2⟩
  apply hf.box_inj (sub hv) (sub hw)
  rw [← hf.ordinary_val hv,← hf.ordinary_val hw]
  exact congrArg (fun z : ℂ => (↑z : SphereC)) e

private theorem upper_from_mid (hm : 0 < sphereHeight (f (site h mid)))
    (p : ModelSq) (hp : p ∈ modelInt) : 0 < sphereHeight (f (site h p)) := by
  let _ := model_simply
  have conn : IsPreconnected modelInt := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  by_contra! hle
  obtain ⟨v,hv,he⟩ := conn.intermediate_value hp mid_mem
    (sphereHeight.continuous.comp (hf.cont.comp (site_cont h))).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hle,hm.le⟩)
  exact hf.core_off ((site_core hf.pos v).mpr hv) he

private def upper_rectangle (hf : EllipticData f h) (hm : 0 < sphereHeight (f (site h mid))) : RectangleMap := by
  have hi : Function.Injective (fun p => f (site h p)) :=
    fun p q e => site_inj hf.pos (hf.box_inj (site_mem hf.pos p) (site_mem hf.pos q) e)
  refine {
    S := ⟨fun p => f (site h p),hf.cont.comp (site_cont h)⟩
    upper := hf.upper_from_mid hm
    single := fun _ _ _ e => hi e
    total := ?_
    width := 1/2
    height := h/2
    width_pos := by norm_num
    height_pos := half_pos hf.pos
    injective := hi
    boundary := fun p hp => hf.box_boundary (site_mem hf.pos p)
      (fun he => hp ((site_core hf.pos p).mp he))
    S₀ := fun z => planeChart (f (z-1/4))
    agrees := fun p hp => (hf.ordinary_val ((site_core hf.pos p).mpr hp)).symm
    analytic := ?_ }
  · intro t
    obtain ⟨z,hz,he⟩ := hf.box_full t
    obtain ⟨p,rfl⟩ := site_full hf.pos _ hz
    exact ⟨p,he⟩
  · intro p hp
    have hc := (site_core hf.pos p).mpr hp
    have d := (hf.analytic _ (hf.finite_interior hc)).differentiableAt.hasDerivAt
    have eq := d.comp (position (1/2) (h/2) p)
      ((hasDerivAt_id' (position (1/2) (h/2) p)).sub_const (1/4))
    exact ⟨_,eq,mul_ne_zero (hf.ordinary_derivative hc) one_ne_zero⟩

/-- The two choices of sign are exactly the opposite rectangles. The
centre must land in the upper half-plane for one of them. -/
theorem exists_rectangle :
    ∃ (M : RectangleMap) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ M.width = 1/2 ∧ M.height = h/2 ∧
      (∀ p, M.S p = f (ε*(position (1/2) (h/2) p-1/4))) ∧
      (∀ z, M.S₀ z = planeChart (f (ε*(z-1/4)))) := by
  rcases (hf.core_off ((site_core hf.pos mid).mpr mid_mem)).lt_or_gt with hneg|hpos
  · have hm : 0 < sphereHeight (f (-site h mid)) := by
      rw [neg_mid,hf.real_eq,sphereHeight_neg]
      exact neg_pos.mpr hneg
    refine ⟨hf.opposite.upper_rectangle hm,-1,Or.inr rfl,rfl,rfl,?_,?_⟩
    · intro p
      rw [neg_one_mul]
      rfl
    · intro z
      rw [neg_one_mul]
      rfl
  · refine ⟨hf.upper_rectangle hpos,1,Or.inl rfl,rfl,rfl,?_,?_⟩
    · intro p
      rw [one_mul]
      rfl
    · intro z
      rw [one_mul]
      rfl

end PolygonLift.RealFraction.EllipticData
#print axioms PolygonLift.RealFraction.EllipticData.exists_rectangle
