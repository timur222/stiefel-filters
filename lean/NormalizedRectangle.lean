module
public import JacobiOrientation
public import EllipticModulus

/-! The sign, aspect ratio and scale have all been fixed. The endpoints
are arbitrary positive reals. The factorization includes the closed edges. -/
@[expose] public section
open Complex Topology Set
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction
open Theta

theorem normalized_presentation (F : RealFraction) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (h : ℝ) (s : ℂ) (M : RectangleMap), 0 < h ∧ s = cornerScale (I*h) a ∧
      s ≠ 0 ∧ conj s = s ∧ F.JacobiPresentation M h s 1 ∧
      cell (I*h) s (-1/4) = ↑(-(a:ℂ)) ∧ cell (I*h) s (1/4) = ↑(a:ℂ) ∧
      cell (I*h) s (1/4+I*h/2) = ↑(b:ℂ) ∧ cell (I*h) s (-1/4+I*h/2) = ↑(-(b:ℂ)) := by
  obtain ⟨h,s,hh,rfl,hs,hr,h₁,h₂,h₃,h₄⟩ := exists_normalized_cell ha hab
  obtain ⟨M,hm⟩ := F.jacobi_orientation hh ha
  exact ⟨h,_,M,hh,rfl,hs,hr,hm,h₂,h₁,h₃,h₄⟩

theorem tolerance_presentation (F : RealFraction) {μ : ℝ} (h₁ : 0 < μ) (h₂ : μ < 1) :
    ∃ (h : ℝ) (s : ℂ) (M : RectangleMap), 0 < h ∧ s = cornerScale (I*h) ((1-μ:ℝ):ℂ) ∧
      s ≠ 0 ∧ conj s = s ∧ F.JacobiPresentation M h s 1 ∧
      cell (I*h) s (-1/4) = ↑(-((1-μ:ℝ):ℂ)) ∧ cell (I*h) s (1/4) = ↑((1-μ:ℝ):ℂ) ∧
      cell (I*h) s (1/4+I*h/2) = ↑((1+μ:ℝ):ℂ) ∧
      cell (I*h) s (-1/4+I*h/2) = ↑(-((1+μ:ℝ):ℂ)) :=
  F.normalized_presentation (a := 1-μ) (b := 1+μ) (by linarith) (by linarith)

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.tolerance_presentation
