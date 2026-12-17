module
public import ThetaHalfPeriod
public import ThetaConvergence
public import ThetaDivisor

/-! From the degree of the restricted theta bundle to the projection.
We keep lifts local. Neither a choice of one globally continuous Abel
integral nor a formula for the cross ratio is assumed. -/
@[expose] public section
open Matrix Complex Set Filter Topology
open scoped ENat OnePoint
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ} {Y : Type} [TopologicalSpace Y]

/-- A map of a curve into the complex torus. The period representatives
in `value` can jump, the chart lifts are analytic. -/
structure TorusMap (Y : Type) [TopologicalSpace Y] (T : Period g) where
  symm : Tᵀ = T
  pos : (T.map im).PosDef
  chart : Y → OpenPartialHomeomorph Y ℂ
  mem : ∀ p, p ∈ (chart p).source
  value : Y → Vec g
  lift : Y → ℂ → Vec g
  hol : ∀ p, AnalyticAt ℂ (lift p) (chart p p)
  agree : ∀ p, ∀ᶠ z in 𝓝 (chart p p), ∃ m n : IntVec g,
    value ((chart p).symm z) = shift T (lift p z) m n

namespace TorusMap
variable {T : Period g} (U : TorusMap Y T)

def sectionAt (a b : IntVec g) (p : Y) (z : ℂ) := character T a b (U.lift p z)
def ord (a b : IntVec g) (p : Y) := analyticOrderAt (U.sectionAt a b p) (U.chart p p)

theorem section_analytic (a b : IntVec g) (p : Y) :
    AnalyticAt ℂ (U.sectionAt a b p) (U.chart p p) :=
  analytic_character U.pos a b (U.hol p)

theorem order_zero (a b : IntVec g) (p : Y) :
    U.ord a b p = 0 ↔ character T a b (U.value p) ≠ 0 := by
  obtain ⟨m,n,e⟩ := (U.agree p).self_of_nhds
  rw [(U.chart p).left_inv (U.mem p)] at e
  rw [ord, (U.section_analytic a b p).analyticOrderAt_eq_zero,e,translate T U.symm]
  simp [sectionAt,exp_ne_zero]

/-- This is the degree input in the projection theorem. A nonzero
restriction of a theta section to the Abel curve has degree g. -/
def DegreeAtMostGenus : Prop :=
  ∀ (a b : IntVec g), (∃ p, character T a b (U.value p) ≠ 0) →
    DegreeBound (U.ord a b) g

/-- A finite certificate at a Weierstrass point. -/
def OddAt (a b : IntVec g) (p : Y) : Prop :=
  ∃ m n : IntVec g, U.value p + U.value p = embed m + T *ᵥ embed n ∧ Odd ((a+n) ⬝ᵥ (b+m))

theorem divisor [DecidableEq Y] (deg : U.DegreeAtMostGenus) (a b : IntVec g)
    (nonzero : ∃ p, character T a b (U.value p) ≠ 0)
    (S : Finset Y) (size : S.card = g) (parity : ∀ p ∈ S, U.OddAt a b p) (p : Y) :
    U.ord a b p = if p ∈ S then 1 else 0 := by
  have bound := deg a b nonzero
  refine exhaust (U.ord a b) S (by rwa [size]) ?_ p
  intro q hq ho
  obtain ⟨m,n,hm,hn⟩ := parity q hq
  exact ((U.order_zero a b q).mp ho) (odd_half_zero T U.symm _ _ _ m n hm hn)

/-- Homogeneous coordinates X/Z on the quotient sphere. The two
distinguished fibres over 0 and 1 consist of one double point each.
The local frame may change discontinuously between charts. -/
structure Coordinate [DecidableEq Y] (i j : Y) where
  X : Y → ℂ
  Z : Y → ℂ
  valid : ∀ p, X p ≠ 0 ∨ Z p ≠ 0
  x : Y → ℂ → ℂ
  y : Y → ℂ → ℂ
  hx : ∀ p, AnalyticAt ℂ (x p) (U.chart p p)
  hy : ∀ p, AnalyticAt ℂ (y p) (U.chart p p)
  orderX : ∀ p, analyticOrderAt (x p) (U.chart p p) = (if p = i then 2 else 0)
  orderY : ∀ p, analyticOrderAt (y p) (U.chart p p) = (if p = j then 2 else 0)
  frame : ∀ p, ∀ᶠ z in 𝓝 (U.chart p p), ∃ u : ℂ, u ≠ 0 ∧
    X ((U.chart p).symm z) = u * x p z ∧
    X ((U.chart p).symm z) - Z ((U.chart p).symm z) = u * y p z

end TorusMap
end PolygonLift.Theta
