module
public import Representation
public import Mathlib.Topology.Order.ProjIcc

/-! Euclidean statement for any given conformal rectangle map. Only S₀,
its continuous extension to the boundary, and its own properties are input.
The cuts, quotient and complex chart depend on the fraction and are derived. -/
@[expose] public section
open Set Topology Filter
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction

def position (a b : ℝ) (p : ModelSq) : ℂ := ⟨a * p.1.val,b * p.2.val⟩

structure RectangleMap extends HalfTile where
  width : ℝ
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height
  injective : Function.Injective S
  boundary : ∀ q ∉ modelInt, sphereHeight (S q) = 0
  S₀ : ℂ → ℂ
  agrees : ∀ q ∈ modelInt, S q = ↑(S₀ (position width height q))
  analytic : ∀ q ∈ modelInt, ∃ s : ℂ, HasDerivAt S₀ s (position width height q) ∧ s ≠ 0

namespace RectangleMap
variable (M : RectangleMap) (F : RealFraction)
    (G : Grid (M.toHalfTile.cuts F)) (i : G.ι)

def unitX (z : ℂ) := (z.re / M.width - G.lo i) / (G.hi i - G.lo i)
def unitY (z : ℂ) := z.im / M.height

/-- Only points in the open column matter. Clamping extends the inverse
affine coordinate map to a continuous function on the whole plane. -/
def param (z : ℂ) : ModelSq :=
  (projIcc 0 1 zero_le_one (M.unitX F G i z),projIcc 0 1 zero_le_one (M.unitY z))

theorem param_cont : Continuous (M.param F G i) := by
  unfold param unitX unitY
  exact (continuous_projIcc.comp (by fun_prop)).prodMk
    (continuous_projIcc.comp (by fun_prop))

theorem unit_position (q : ModelSq) :
    let z := position M.width M.height (G.col i q)
    M.unitX F G i z = q.1.val ∧ M.unitY z = q.2.val := by
  change (M.width * (G.map i q.1).val / M.width - G.lo i) / (G.hi i - G.lo i) = q.1.val ∧
    M.height * q.2.val / M.height = q.2.val
  rw [mul_div_cancel_left₀ _ M.width_pos.ne', mul_div_cancel_left₀ _ M.height_pos.ne',
    G.map_eq, div_eq_iff (sub_pos.mpr (G.lt i)).ne']
  exact ⟨by ring,rfl⟩

theorem param_position (q : ModelSq) :
    M.param F G i (position M.width M.height (G.col i q)) = q := by
  obtain ⟨e,f⟩ := M.unit_position F G i q
  unfold param
  rw [e,f,projIcc_of_mem zero_le_one q.1.property,projIcc_of_mem zero_le_one q.2.property]

theorem local_position (q : ModelSq) (hq : q ∈ modelInt) :
    ∀ᶠ z in 𝓝 (position M.width M.height (G.col i q)),
      M.param F G i z ∈ modelInt ∧
      position M.width M.height (G.col i (M.param F G i z)) = z := by
  obtain ⟨e,f⟩ := M.unit_position F G i q
  have hx : Continuous (M.unitX F G i) := by unfold unitX; fun_prop
  have hy : Continuous M.unitY := by unfold unitY; fun_prop
  filter_upwards [(isOpen_Ioo.preimage hx).mem_nhds (show position M.width M.height (G.col i q)
      ∈ M.unitX F G i ⁻¹' Ioo 0 1 by rw [mem_preimage,e]; exact hq.1),
    (isOpen_Ioo.preimage hy).mem_nhds (show position M.width M.height (G.col i q)
      ∈ M.unitY ⁻¹' Ioo 0 1 by rw [mem_preimage,f]; exact hq.2)] with z hz ht
  change M.unitX F G i z ∈ Ioo 0 1 at hz
  change M.unitY z ∈ Ioo 0 1 at ht
  unfold param
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz),
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  refine ⟨⟨hz,ht⟩,Complex.ext ?_ ?_⟩
  · change M.width * (G.map i ⟨_,Ioo_subset_Icc_self hz⟩).val = z.re
    rw [G.map_eq]
    have w := M.width_pos.ne'
    have g := (sub_pos.mpr (G.lt i)).ne'
    dsimp only [unitX]
    field_simp
    ring
  · exact mul_div_cancel₀ _ M.height_pos.ne'

/-- The actual map from a lifted column into the source upper half-plane
is conformal in the original Euclidean coordinate, reflected when needed. -/
theorem column_conformal (k : Fin F.degree) (q : ModelSq) (hq : q ∈ modelInt) :
    let A := M.toHalfTile.columns F G
    let u := position M.width M.height (G.col i q)
    let x := fun z => planeChart (A.project (k,i,M.param F G i z)).val
    if 0 ≤ sphereHeight (A.branch k (i,q)) then
      DifferentiableAt ℂ x u ∧ deriv x u ≠ 0 ∧ ConformalAt x u
    else
      DifferentiableAt ℂ (x ∘ conj) (conj u) ∧ deriv (x ∘ conj) (conj u) ≠ 0 ∧
        ConformalAt (x ∘ conj) (conj u) := by
  let u := position M.width M.height (G.col i q)
  obtain ⟨s,hd,hs⟩ := M.analytic _ (G.col_int i hq)
  have he : M.param F G i u = q := M.param_position F G i q
  have der : HasDerivAt (fun z => planeChart (M.S (G.col i (M.param F G i z)))) s u := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [M.local_position F G i q hq] with z hz
    rw [M.agrees _ (G.col_int i hz.1),hz.2,planeChart_coe]
  have result := M.toHalfTile.lifted_coordinate F G i k (M.param F G i)
    (M.param_cont F G i).continuousAt (by rw [he]; exact hq) der hs
  dsimp only at result
  rw [he] at result
  exact result

theorem representation :
    let A := M.toHalfTile.columns F (M.toHalfTile.grid F)
    F.Presents A.Xmap A.L := M.toHalfTile.representation F

end RectangleMap
end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.RectangleMap.column_conformal
#print axioms PolygonLift.RealFraction.RectangleMap.representation
