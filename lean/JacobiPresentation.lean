module
public import EllipticSeparation
public import EllipticReal
public import RectangularMap
public import RectangleEdges

/-! No hypotheses on the existence, valency, or conformality of a tile
map. All three are obtained directly from the characteristic sums. -/
@[expose] public section
open Complex Topology Set Filter
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift
open RealFraction

namespace Theta

theorem jacobi_data {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : s ≠ 0) (hr : conj s = s) :
    EllipticData (cell (I*h) s) h := by
  have ht : 0 < (I*h).im := by simpa using hh
  obtain ⟨hc,ho,ha⟩ := cell_global ht hs
  exact ⟨hh,cell_fibre ht hs,cell_conj (by simp) hr,hc,ho,ha⟩

theorem exists_theta_rectangle {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : s ≠ 0) (hr : conj s = s) :
    ∃ (M : RectangleMap) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ M.width = 1/2 ∧ M.height = h/2 ∧
      (∀ p, M.S p = cell (I*h) s (ε*(position (1/2) (h/2) p-1/4))) ∧
      (∀ z, M.S₀ z = planeChart (cell (I*h) s (ε*(z-1/4)))) :=
  (jacobi_data hh hs hr).exists_rectangle

end Theta

namespace RealFraction
open Theta

/-- An angle is assigned to a representative, not to the quotient. On
a seam the numerical angles need not agree, but their cell values do. -/
def tileAngle (M : RectangleMap) (F : RealFraction) (h : ℝ) (ε : ℂ)
    (G : Grid (M.toHalfTile.cuts F)) (k : Fin F.degree) (i : G.ι) (q : ModelSq) : ℂ :=
  let A := M.toHalfTile.columns F G
  let v := ε*(position (1/2) (h/2) (G.col i q)-1/4)
  if 0 ≤ sphereHeight (A.branch k (i,(Classical.choice model_nonempty).val)) then v else conj v

def JacobiPresentation (F : RealFraction) (M : RectangleMap) (h : ℝ) (s ε : ℂ) : Prop :=
  let G := M.toHalfTile.grid F
  let A := M.toHalfTile.columns F G
  M.width = 1/2 ∧ M.height = h/2 ∧
  (∀ p, M.S p = cell (I*h) s (ε*(position (1/2) (h/2) p-1/4))) ∧
  (∀ z, M.S₀ z = planeChart (cell (I*h) s (ε*(z-1/4)))) ∧
  F.Presents A.Xmap A.L ∧
  ∀ (k : Fin F.degree) (i : G.ι) (q : ModelSq),
    A.L (Quotient.mk (Setoid.ker A.project) (k,i,q)) =
      cell (I*h) s (tileAngle M F h ε G k i q)

theorem presentation_of_rectangle (F : RealFraction) (M : RectangleMap) {h : ℝ} {s ε : ℂ}
    (hr : conj s = s) (hw : M.width = 1/2) (hh : M.height = h/2)
    (ht : ∀ p, M.S p = cell (I*h) s (ε*(position (1/2) (h/2) p-1/4)))
    (ha : ∀ z, M.S₀ z = planeChart (cell (I*h) s (ε*(z-1/4)))) :
    F.JacobiPresentation M h s ε := by
  let G := M.toHalfTile.grid F
  refine ⟨hw,hh,ht,ha,M.representation F,?_⟩
  intro k i q
  rw [M.toHalfTile.columns_value F G k i q]
  dsimp only [tileAngle]
  rw [ht]
  split
  · rfl
  · exact (cell_conj (by simp) hr _).symm

/-- Every nonconstant real rational map, with arbitrary positive aspect
ratio and arbitrary nonzero real scale. The rectangles and the two maps
of the factorization belong to one and the same construction. -/
theorem theta_rectangular_representation (F : RealFraction) {h : ℝ} (hh : 0 < h)
    {s : ℂ} (hs : s ≠ 0) (hr : conj s = s) :
    ∃ (M : RectangleMap) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ F.JacobiPresentation M h s ε := by
  obtain ⟨M,ε,he,hw,hb,ht,ha⟩ := exists_theta_rectangle hh hs hr
  exact ⟨M,ε,he,F.presentation_of_rectangle M hr hw hb ht ha⟩

end RealFraction
end PolygonLift
#print axioms PolygonLift.RealFraction.theta_rectangular_representation
