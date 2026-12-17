module
public import ThetaJacobian
public import ThetaWinding

/-! Linearity modulo periods of an elliptic phase on the Abel image.
Matched jumps make the difference of the two local integrals a
single-valued analytic scalar on the compact curve. -/
@[expose] public section
open Matrix Complex Set Filter Topology
noncomputable section
namespace PolygonLift.Theta.TorusMap
variable {g : ℕ} {Y : Type} [TopologicalSpace Y] {T : Period g} {τ : ℂ}

/-- The representatives `v` can jump by periods. In each chart they have
an analytic lift with the same period labels as the local Abel lift. -/
structure Phase (U : TorusMap Y T) (τ : ℂ) where
  p : IntVec g
  q : IntVec g
  r : IntVec g
  s : IntVec g
  periods : T *ᵥ direction τ p q = direction τ r s
  v : Y → ℂ
  compatible : ∀ x : Y, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (U.chart x x) ∧
    ∀ᶠ z in 𝓝 (U.chart x x), ∃ m n : IntVec g,
      U.value ((U.chart x).symm z) = shift T (U.lift x z) m n ∧
      v ((U.chart x).symm z) = f z + ((p ⬝ᵥ m + n ⬝ᵥ r : ℤ) : ℂ) +
        τ * ((q ⬝ᵥ m + n ⬝ᵥ s : ℤ) : ℂ)

namespace Phase
variable {U : TorusMap Y T}

def angle (P : U.Phase τ) (o : Y) (u : Vec g) : ℂ :=
  P.v o + direction τ P.p P.q ⬝ᵥ u

theorem shift_eval (P : U.Phase τ) (u : Vec g) (m n : IntVec g) :
    direction τ P.p P.q ⬝ᵥ shift T u m n =
      direction τ P.p P.q ⬝ᵥ u + ((P.p ⬝ᵥ m + n ⬝ᵥ P.r : ℤ) : ℂ) +
        τ * ((P.q ⬝ᵥ m + n ⬝ᵥ P.s : ℤ) : ℂ) := by
  unfold shift
  rw [dotProduct_add,dotProduct_add,symmetry T U.symm _ (embed n),P.periods]
  simp only [direction,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    smul_eq_mul,embed_dot,Int.cast_add]
  ring

/-- Subtracting the linear form cancels the jumps exactly, including
at points where neither representative is continuous. -/
theorem analytic_difference (P : U.Phase τ) (x : Y) :
    AnalyticAt ℂ ((fun y => P.v y - direction τ P.p P.q ⬝ᵥ U.value y) ∘
      (U.chart x).symm) (U.chart x x) := by
  obtain ⟨f,hf,h⟩ := P.compatible x
  have hd : AnalyticAt ℂ (fun z => direction τ P.p P.q ⬝ᵥ U.lift x z) (U.chart x x) := by
    obtain ⟨s,hs,hop,hx⟩ := mem_nhds_iff.mp (U.hol x).eventually_analyticAt
    refine DifferentiableOn.analyticAt (s:=s) ?_ (hop.mem_nhds hx)
    intro z hz
    have hu := (hs hz).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    unfold dotProduct
    fun_prop
  apply (hf.fun_sub hd).congr
  filter_upwards [h] with z hz
  obtain ⟨m,n,hu,hv⟩ := hz
  rw [Function.comp_apply,hu,hv,P.shift_eval]
  ring

/-- On the Abel image the elliptic phase is the affine linear
functional determined by its period data and the base point. -/
theorem linear [CompactSpace Y] [ConnectedSpace Y] (P : U.Phase τ)
    (o : Y) (ho : U.abelMap o = 0) (y : Y) (u : Vec g) (hu : U.abelMap y = cls T u) :
    ∃ m n : ℤ, P.v y = P.angle o u + m + τ * n := by
  obtain ⟨m,n,hy⟩ := (cls_eq T u (U.value y)).mp hu.symm
  obtain ⟨j,k,h₀⟩ := (cls_eq T 0 (U.value o)).mp ((map_zero _).trans ho.symm)
  have he := constant_of_analytic_charts
    (fun x => P.v x - direction τ P.p P.q ⬝ᵥ U.value x)
    (fun x => ⟨U.chart x,U.mem x,P.analytic_difference x⟩) y o
  rw [hy,h₀,P.shift_eval,P.shift_eval,dotProduct_zero] at he
  refine ⟨P.p ⬝ᵥ m + n ⬝ᵥ P.r - (P.p ⬝ᵥ j + k ⬝ᵥ P.r),
    P.q ⬝ᵥ m + n ⬝ᵥ P.s - (P.q ⬝ᵥ j + k ⬝ᵥ P.s),?_⟩
  rw [angle,Int.cast_sub,Int.cast_sub]
  linear_combination he

/-- At a corner phase inversion of the Abel argument is the reflection
t ↦ 1/2 - t modulo periods. -/
theorem flip (P : U.Phase τ) (o : Y)
    (hc : ∃ m n : ℤ, 2 * P.v o = 1/2 + m + τ*n) (u : Vec g) :
    ∃ m n : ℤ, P.angle o (-u) = 1/2 - P.angle o u + m + τ*n := by
  obtain ⟨m,n,h⟩ := hc
  refine ⟨m,n,?_⟩
  rw [angle,angle,dotProduct_neg]
  linear_combination h

end Phase
end PolygonLift.Theta.TorusMap
#print axioms PolygonLift.Theta.TorusMap.Phase.analytic_difference
#print axioms PolygonLift.Theta.TorusMap.Phase.linear
#print axioms PolygonLift.Theta.TorusMap.Phase.flip
