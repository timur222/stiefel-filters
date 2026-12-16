module
public import ValueCharts
public import StraightTiles

/-! A coordinate on the entire interior of the quotient, and compatibility
with every complex coordinate in which the tile value is meromorphic. -/
@[expose] public section
open Set Topology Filter
open scoped OnePoint
noncomputable section
namespace PolygonLift
abbrev ClosedHalf := {x : SphereC // 0 ≤ sphereHeight x}

def asHalf (z : ℂ) : ClosedHalf :=
  if h : 0 ≤ sphereHeight (↑z) then ⟨↑z,h⟩ else ⟨∞,le_of_eq sphereHeight_inf.symm⟩

theorem height_pos (z : ℂ) : 0 < sphereHeight (↑z) ↔ 0 < z.im := by
  have hp : 0 < 1 + ‖z‖ := by positivity
  rw [sphereHeight_coe, lt_div_iff₀ hp, zero_mul, lt_div_iff₀ hp, zero_mul]

theorem asHalf_val {z : ℂ} (h : 0 < z.im) : (asHalf z).val = (↑z : SphereC) := by
  simp only [asHalf, dite_eq_left ((height_pos z).mpr h).le]

theorem pos_finite {t : SphereC} (h : 0 < sphereHeight t) : (↑(planeChart t) : SphereC) = t := by
  induction t using OnePoint.rec with
  | infty => simp at h
  | coe z => rw [planeChart_coe]

def halfChart : OpenPartialHomeomorph ClosedHalf ℂ where
  toFun p := planeChart p.val
  invFun := asHalf
  source := {p | 0 < sphereHeight p.val}
  target := {z | 0 < z.im}
  map_source' := by
    intro p hp
    exact (height_pos _).mp (by rwa [pos_finite hp])
  map_target' := by
    intro z hz
    change 0 < sphereHeight (asHalf z).val
    rw [asHalf_val hz]
    exact (height_pos _).mpr hz
  left_inv' := by
    intro p hp
    have hi := (height_pos (planeChart p.val)).mp (by rwa [pos_finite hp])
    exact Subtype.ext ((asHalf_val hi).trans (pos_finite hp))
  right_inv' := by
    intro z hz
    rw [asHalf_val hz, planeChart_coe]
  open_source := isOpen_lt continuous_const (sphereHeight.continuous.comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := by
    refine planeChart.continuousOn.comp continuous_subtype_val.continuousOn ?_
    intro p hp
    change p.val ∈ planeChart.source
    exact (pos_finite hp) ▸ coe_mem_planeChart _
  continuousOn_invFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact OnePoint.continuous_coe.continuousOn.congr fun z hz => asHalf_val hz

namespace RealFraction
variable {Y : Type} [TopologicalSpace Y] (F : RealFraction)
    (X : Y ≃ₜ ClosedHalf) (L : Y → SphereC)

def surfaceChart : OpenPartialHomeomorph Y ℂ :=
  X.toOpenPartialHomeomorph.trans halfChart

theorem chart_target : (surfaceChart X).target = {z | 0 < z.im} := by
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h,mem_univ _⟩⟩

theorem chart_source : (surfaceChart X).source = {p | 0 < sphereHeight (X p).val} := by
  ext p
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

variable (eq : ∀ p, L p = F.R (X p).val)
include eq

theorem chart_L {p : Y} (hp : p ∈ (surfaceChart X).source) :
    F.planar (surfaceChart X p) = planeChart (L p) := by
  change planeChart (F.R (↑(planeChart (X p).val))) = _
  rw [eq, pos_finite (show 0 < sphereHeight (X p).val from hp.2)]

theorem meromorphic_L {z : ℂ} (hz : 0 < z.im) :
    MeromorphicAt (planeChart ∘ L ∘ (surfaceChart X).symm) z := by
  have ht : z ∈ (surfaceChart X).target := by rw [chart_target]; exact hz
  apply (F.planar_meromorphic z).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((surfaceChart X).open_target.mem_nhds ht)] with w hw
  have e := F.chart_L X L eq ((surfaceChart X).map_target hw)
  rw [(surfaceChart X).right_inv hw] at e
  exact e

/-- On every overlap with a chart in which L is meromorphic the transition is
holomorphic with nonzero derivative. This includes vertices and poles. -/
theorem compatible (e : OpenPartialHomeomorph Y ℂ) {u : ℂ}
    (hu : u ∈ e.target) (hi : e.symm u ∈ (surfaceChart X).source)
    (hm : MeromorphicAt (planeChart ∘ L ∘ e.symm) u) :
    let b := e.symm.trans (surfaceChart X)
    AnalyticAt ℂ b u ∧ deriv b u ≠ 0 ∧ ConformalAt b u := by
  let b := e.symm.trans (surfaceChart X)
  have hs : u ∈ b.source := ⟨hu,hi⟩
  apply F.transition b hs
  apply hm.congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (b.open_source.mem_nhds hs)] with w hw
  exact (F.chart_L X L eq (p := e.symm w) hw.2).symm

end RealFraction
end PolygonLift

#print axioms PolygonLift.RealFraction.meromorphic_L
#print axioms PolygonLift.RealFraction.compatible
