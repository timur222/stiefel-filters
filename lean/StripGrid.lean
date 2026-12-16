module
public import RationalTiles
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic.Linarith

/-! Straight cuts at finitely many prescribed coordinates in the unit interval. -/
@[expose] public section
open Set
noncomputable section
namespace PolygonLift.RealFraction

abbrev GridUnit := ↥(Icc (0:ℝ) 1)

/-- Each closed interval has its own affine coordinate. An interior point has
only one representative even when boundary points are admitted. -/
structure Grid (B : Set ℝ) where
  ι : Type
  fin : Finite ι
  lo : ι → ℝ
  hi : ι → ℝ
  lo_nonneg : ∀ i, 0 ≤ lo i
  hi_le_one : ∀ i, hi i ≤ 1
  lt : ∀ i, lo i < hi i
  map : ι → C(GridUnit, GridUnit)
  map_eq : ∀ i t, (map i t).val = (1-t.val)*lo i + t.val*hi i
  avoids : ∀ i t, t.val ∈ Ioo (0:ℝ) 1 → (map i t).val ∉ B
  single : ∀ i t, t.val ∈ Ioo (0:ℝ) 1 → ∀ j v, map i t = map j v → i = j ∧ t = v
  onto : ∀ x : GridUnit, ∃ i t, map i t = x

namespace Grid

private abbrev Gap (S : Set ℝ) :=
  {p : ℝ × ℝ // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ z ∈ S, z ∉ Ioo p.1 p.2}

private theorem cover {S : Set ℝ} (fin : S.Finite) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (x : GridUnit) : ∃ i : Gap S, x.val ∈ Icc i.val.1 i.val.2 := by
  rcases x.property.2.eq_or_lt with h|h
  · obtain ⟨a,⟨ha,lt⟩,max⟩ := Set.exists_max_image (S ∩ Iio 1) id
      (fin.inter_of_left _) ⟨0,h0,zero_lt_one⟩
    refine ⟨⟨(a,1),ha,h1,lt,?_⟩,by rw [h]; exact ⟨le_of_lt lt,le_rfl⟩⟩
    exact fun z hz he => he.1.not_ge (max z ⟨hz,he.2⟩)
  · obtain ⟨a,⟨ha,le⟩,max⟩ := Set.exists_max_image (S ∩ Iic x.val) id
      (fin.inter_of_left _) ⟨0,h0,x.property.1⟩
    obtain ⟨b,⟨hb,lt⟩,min⟩ := Set.exists_min_image (S ∩ Ioi x.val) id
      (fin.inter_of_left _) ⟨1,h1,h⟩
    refine ⟨⟨(a,b),ha,hb,lt_of_le_of_lt le lt,?_⟩,le,le_of_lt lt⟩
    intro z hz he
    rcases le_or_gt z x.val with l|r
    · exact he.1.not_ge (max z ⟨hz,l⟩)
    · exact he.2.not_ge (min z ⟨hz,r⟩)

private theorem unique {S : Set ℝ} {i j : Gap S} {x : ℝ}
    (hi : x ∈ Ioo i.val.1 i.val.2) (hj : x ∈ Icc j.val.1 j.val.2) : i = j := by
  have lj : j.val.1 ≤ i.val.1 := le_of_not_gt fun h =>
    i.property.2.2.2 _ j.property.1 ⟨h,lt_of_le_of_lt hj.1 hi.2⟩
  have rj : i.val.2 ≤ j.val.2 := le_of_not_gt fun h =>
    i.property.2.2.2 _ j.property.2.1 ⟨lt_of_lt_of_le hi.1 hj.2,h⟩
  exact Subtype.ext (Prod.ext (le_antisymm (le_of_not_gt (fun h =>
    j.property.2.2.2 _ i.property.1 ⟨h,lt_of_lt_of_le hi.1 hj.2⟩)) lj)
    (le_antisymm rj (le_of_not_gt (fun h =>
      j.property.2.2.2 _ i.property.2.1 ⟨lt_of_le_of_lt hj.1 hi.2,h⟩))))

private def valAt {S : Set ℝ} (i : Gap S) (t : GridUnit) : ℝ :=
  (1-t.val)*i.val.1 + t.val*i.val.2

private theorem bounds {S : Set ℝ} (i : Gap S) (t : GridUnit) :
    valAt i t ∈ Icc i.val.1 i.val.2 := by
  have h := sub_nonneg.mpr i.property.2.2.1.le
  unfold valAt
  constructor
  · nlinarith [mul_nonneg t.property.1 h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) h]

private theorem inside {S : Set ℝ} (i : Gap S) (t : GridUnit) (ht : t.val ∈ Ioo (0:ℝ) 1) :
    valAt i t ∈ Ioo i.val.1 i.val.2 := by
  have h := sub_pos.mpr i.property.2.2.1
  unfold valAt
  constructor
  · nlinarith [mul_pos ht.1 h]
  · nlinarith [mul_pos (sub_pos.mpr ht.2) h]

end Grid
open Grid

theorem grid_exists (B : Set ℝ) (fin : B.Finite) : Nonempty (Grid B) := by
  let S := insert (0:ℝ) (insert 1 (B ∩ Icc 0 1))
  have hs : S.Finite := ((fin.inter_of_left _).insert 1).insert 0
  have sub : S ⊆ Icc (0:ℝ) 1 := by
    rintro x (rfl|rfl|h)
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact h.2
  have mem (i : Gap S) (t : GridUnit) : valAt i t ∈ Icc (0:ℝ) 1 :=
    ⟨(sub i.property.1).1.trans (bounds i t).1,
      (bounds i t).2.trans (sub i.property.2.1).2⟩
  let m (i : Gap S) : C(GridUnit,GridUnit) :=
    ⟨fun t => ⟨valAt i t,mem i t⟩, by unfold valAt; fun_prop⟩
  refine ⟨⟨Gap S, ?_, fun i => i.val.1, fun i => i.val.2,
    fun i => (sub i.property.1).1, fun i => (sub i.property.2.1).2,
    fun i => i.property.2.2.1, m, fun _ _ => rfl, ?_, ?_, ?_⟩⟩
  · exact ((hs.prod hs).subset (fun _ h => ⟨h.1,h.2.1⟩)).to_subtype
  · intro i t ht h
    exact i.property.2.2.2 _ (Or.inr (Or.inr ⟨h,mem i t⟩)) (inside i t ht)
  · intro i t ht j v eq
    have e : valAt i t = valAt j v := congrArg Subtype.val eq
    have ij : i = j := unique (inside i t ht) (e.symm ▸ bounds j v)
    subst j
    refine ⟨rfl,Subtype.ext ?_⟩
    apply mul_right_cancel₀ (sub_pos.mpr i.property.2.2.1).ne'
    unfold valAt at e
    linarith
  · intro x
    obtain ⟨i,l,r⟩ := cover hs (Or.inl rfl) (Or.inr (Or.inl rfl)) x
    have h := sub_pos.mpr i.property.2.2.1
    let t : GridUnit := ⟨(x.val-i.val.1)/(i.val.2-i.val.1),
      div_nonneg (sub_nonneg.mpr l) h.le, (div_le_one h).mpr (sub_le_sub r le_rfl)⟩
    refine ⟨i,t,Subtype.ext ?_⟩
    have e : t.val * (i.val.2-i.val.1) = x.val-i.val.1 := div_mul_cancel₀ _ h.ne'
    change valAt i t = x.val
    unfold valAt
    linarith

end PolygonLift.RealFraction

#print axioms PolygonLift.RealFraction.grid_exists
