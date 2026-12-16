module
public import RationalTiles

/-! A slit from an interior point of the square to the corner (0,0).
The two vertical sides parametrize the banks, and the base collapses to the tip. -/
@[expose] public section
open Set
noncomputable section
namespace PolygonLift.RealFraction
abbrev UnitSquare := ↥(Set.Icc (0:ℝ) 1) × ↥(Set.Icc (0:ℝ) 1)

def squareInt : Set UnitSquare :=
  {x | x.1.val ∈ Set.Ioo (0:ℝ) 1 ∧ x.2.val ∈ Set.Ioo (0:ℝ) 1}

private def b (t : ℝ) := min 1 (max 0 (min t (3-t)))

private def rim (x y : ℝ) : Prop :=
  x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ (x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1)

private lemma edge {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    (b (t-1) = 0 ∧ b t = t) ∨ (b t = 1 ∧ b (t-1) = t-1) ∨
    (b (t-1) = 1 ∧ b t = 3-t) ∨ (b t = 0 ∧ b (t-1) = 4-t) := by
  simp only [b, max_def, min_def]
  grind

private lemma bounds (t : ℝ) : b t ∈ Icc (0:ℝ) 1 := by
  simp only [b, max_def, min_def]
  grind

private lemma onRim {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) : rim (b t) (b (t-1)) := by
  refine ⟨bounds _,bounds _,?_⟩
  have := edge ht
  grind

private lemma unique {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 4) (hu : u ∈ Icc (0:ℝ) 4)
    (hx : b t = b u) (hy : b (t-1) = b (u-1)) : t = u := by
  have hh := edge (Ioo_subset_Icc_self ht)
  have hk := edge hu
  grind

private lemma ontoRim {x y : ℝ} (h : rim x y) :
    ∃ t ∈ Icc (0:ℝ) 4, b t = x ∧ b (t-1) = y := by
  obtain ⟨hx,hy,h|h|h|h⟩ := h
  · refine ⟨4-y, ?_⟩
    simp only [b,min_def,max_def]
    grind
  · refine ⟨1+y, ?_⟩
    simp only [b,min_def,max_def]
    grind
  · refine ⟨x, ?_⟩
    simp only [b,min_def,max_def]
    grind
  · refine ⟨3-x, ?_⟩
    simp only [b,min_def,max_def]
    grind

private def gauge (a x : ℝ) := max ((a-x)/a) ((x-a)/(1-a))
private def lin (a r c : ℝ) := a + r*(c-a)

private lemma gauge_le {a x r : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    gauge a x ≤ r ↔ a - r*a ≤ x ∧ x ≤ a + r*(1-a) := by
  rw [gauge, max_le_iff, div_le_iff₀ ha.1, div_le_iff₀ (sub_pos.mpr ha.2)]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

private lemma gauge_zero {a x : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    0 ≤ gauge a x := by
  obtain ⟨hl,hu⟩ := (gauge_le ha (x:=x)).mp le_rfl
  linarith

private lemma gauge_one {a x : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : gauge a x ≤ 1 := by
  rw [gauge_le ha]; simpa using hx

private lemma lin_bound {a r c : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) :
    lin a r c ∈ Icc (0:ℝ) 1 ∧ (r < 1 → lin a r c ∈ Ioo (0:ℝ) 1) := by
  rcases ha with ⟨a₁,a₂⟩
  rcases hr with ⟨r₁,r₂⟩
  rcases hc with ⟨c₁,c₂⟩
  have h := mul_nonneg r₁ c₁
  have k := mul_nonneg r₁ (sub_nonneg.mpr c₂)
  unfold lin
  constructor
  · have := mul_nonneg (sub_nonneg.mpr r₂) a₁.le
    have := mul_nonneg (sub_nonneg.mpr r₂) (sub_nonneg.mpr a₂.le)
    constructor <;> linarith
  · intro ht
    have := mul_pos (sub_pos.mpr ht) a₁
    have := mul_pos (sub_pos.mpr ht) (sub_pos.mpr a₂)
    constructor <;> linarith

private lemma gauge_lin {a c r : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) :
    gauge a (lin a r c) ≤ r ∧ (gauge a (lin a r c) = r ↔ c = 0 ∨ c = 1 ∨ r = 0) := by
  have h := mul_nonneg hr hc.1
  have k := mul_nonneg hr (sub_nonneg.mpr hc.2)
  have he : gauge a (lin a r c) ≤ r := by
    rw [gauge_le ha,lin]
    constructor <;> linarith
  refine ⟨he,?_⟩
  have eq : ∀ {i j : ℝ}, max i j ≤ r → (max i j = r ↔ i = r ∨ j = r) := by
    intro i j hh
    rcases le_total i j with hl|hl
    · rw [max_eq_right hl] at *
      grind
    · rw [max_eq_left hl] at *
      grind
  rw [gauge, eq he, div_eq_iff ha.1.ne', div_eq_iff (sub_pos.mpr ha.2).ne']
  unfold lin at *
  have hl : a - (a + r*(c-a)) = r*a ↔ r*c = 0 := by constructor <;> intro <;> linarith
  have hu : a + r*(c-a) - a = r*(1-a) ↔ r*(c-1) = 0 := by constructor <;> intro <;> linarith
  rw [hl,hu,mul_eq_zero,mul_eq_zero,sub_eq_zero]
  grind

private lemma radial {a x r : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hx : gauge a x ≤ r) :
    ∃ c ∈ Icc (0:ℝ) 1, lin a r c = x ∧ (gauge a x = r → c = 0 ∨ c = 1) := by
  let c := (x-a+r*a)/r
  obtain ⟨hl,hu⟩ := (gauge_le ha).mp hx
  have hc : c ∈ Icc (0:ℝ) 1 := by
    rw [mem_Icc]
    exact ⟨div_nonneg (by linarith) hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩
  have e : lin a r c = x := by
    have hh := div_mul_cancel₀ (x-a+r*a) hr.ne'
    unfold lin c
    linarith
  refine ⟨c,hc,e,fun h => ?_⟩
  rw [← e] at h
  have := (gauge_lin ha hc hr.le).2.mp h
  exact this.imp_right fun h' => h'.resolve_right hr.ne'

private lemma gauge_pair {a d t r : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 4) (hr : 0 ≤ r) :
    max (gauge a (lin a r (b t))) (gauge d (lin d r (b (t-1)))) = r := by
  obtain ⟨hx,hy,h⟩ := onRim ht
  obtain ⟨u,v⟩ := gauge_lin ha hx hr
  obtain ⟨w,z⟩ := gauge_lin hd hy hr
  apply le_antisymm (max_le u w)
  rcases h with e|e|e|e
  · exact le_max_of_le_left (v.mpr (.inl e)).ge
  · exact le_max_of_le_left (v.mpr (.inr (.inl e))).ge
  · exact le_max_of_le_right (z.mpr (.inl e)).ge
  · exact le_max_of_le_right (z.mpr (.inr (.inl e))).ge

theorem squareCut : ∀ p ∈ squareInt, ∃ g : CutMap UnitSquare squareInt,
    p ∉ g.map '' squareInt := by
  rintro p ⟨ha,hd⟩
  let G : C(UnitSquare,UnitSquare) :=
    ⟨fun z => (⟨lin p.1.val z.2.val (b (4*z.1.val)),
        (lin_bound ha z.2.property (bounds _)).1⟩,
      ⟨lin p.2.val z.2.val (b (4*z.1.val-1)),
        (lin_bound hd z.2.property (bounds _)).1⟩), by unfold lin b; fun_prop⟩
  let rad (x : UnitSquare) := max (gauge p.1.val x.1.val) (gauge p.2.val x.2.val)
  have rg (x : UnitSquare) : rad (G x) = x.2.val := by
    exact gauge_pair ha hd (t:=4*x.1.val) (by
      have := x.1.property
      grind) x.2.property.1
  have rp : rad p = 0 := by
    simp [rad,gauge]
  refine ⟨⟨G, ?_, ?_, ?_⟩,?_⟩
  · intro x
    have u : gauge p.1.val x.1.val ≤ rad x := le_max_left _ _
    have v : gauge p.2.val x.2.val ≤ rad x := le_max_right _ _
    have upper : rad x ≤ 1 :=
      max_le (gauge_one ha x.1.property) (gauge_one hd x.2.property)
    rcases (gauge_zero ha |>.trans u).eq_or_lt with h|h
    · obtain ⟨e,f⟩ := (gauge_le ha).mp (u.trans h.ge)
      obtain ⟨i,j⟩ := (gauge_le hd).mp (v.trans h.ge)
      refine ⟨(⟨0,by simp⟩,⟨0,by simp⟩),Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change lin p.1.val 0 _ = x.1.val
        simp [lin]
        linarith
      · change lin p.2.val 0 _ = x.2.val
        simp [lin]
        linarith
    obtain ⟨c,hc,ec,bc⟩ := radial ha h u
    obtain ⟨d,hb,ed,bd⟩ := radial hd h v
    have e : rim c d := by
      refine ⟨hc,hb,?_⟩
      rcases le_total (gauge p.1.val x.1.val) (gauge p.2.val x.2.val) with l|l
      · exact .inr (.inr (bd (max_eq_right l).symm))
      · exact (bc (max_eq_left l).symm).imp_right Or.inl
    obtain ⟨t,ht,et,eu⟩ := ontoRim e
    refine ⟨(⟨t/4,by constructor <;> linarith [ht.1,ht.2]⟩,⟨rad x,h.le,upper⟩),
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change lin p.1.val (rad x) (b (4*(t/4))) = x.1.val
      rwa [show 4*(t/4)=t by ring,et]
    · change lin p.2.val (rad x) (b (4*(t/4)-1)) = x.2.val
      rwa [show 4*(t/4)=t by ring,eu]
  · rintro x ⟨_,h⟩
    exact ⟨(lin_bound ha x.2.property (bounds _)).2 h.2,
      (lin_bound hd x.2.property (bounds _)).2 h.2⟩
  · rintro x ⟨hx,hr⟩ y e
    have eq := (rg x).symm.trans ((congrArg rad e).trans (rg y))
    have i : lin p.1.val x.2.val (b (4*x.1.val)) =
        lin p.1.val y.2.val (b (4*y.1.val)) := congrArg (fun z => z.1.val) e
    have j : lin p.2.val x.2.val (b (4*x.1.val-1)) =
        lin p.2.val y.2.val (b (4*y.1.val-1)) := congrArg (fun z => z.2.val) e
    rw [← eq,lin,lin] at i j
    have h₁ := sub_left_inj.mp (mul_left_cancel₀ hr.1.ne' (add_left_cancel i))
    have h₂ := sub_left_inj.mp (mul_left_cancel₀ hr.1.ne' (add_left_cancel j))
    have hy := y.1.property
    have ee := unique (t:=4*x.1.val) (u:=4*y.1.val) (by grind) (by grind) h₁ h₂
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext eq)
  · rintro ⟨x,⟨_,h⟩,e⟩
    change G x = p at e
    have := rg x
    rw [e,rp] at this
    exact h.1.ne this

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.squareCut
