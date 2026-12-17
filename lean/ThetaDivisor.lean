module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Choose

/-! Divisor comparison for two sections on a compact connected complex curve.
No global holomorphic representative is needed. A point-dependent common
nonzero multiplier allows arbitrary choices of lifts to the universal cover. -/
@[expose] public section

open Set Filter Topology
namespace PolygonLift.Theta
variable {Y : Type} [TopologicalSpace Y]

/-- At p the two sections, expressed in the same local trivialization, have
the same vanishing order k. The multiplier m need not be continuous. -/
def SameOrderAt (e : OpenPartialHomeomorph Y ℂ) (p : Y) (F G : Y → ℂ) : Prop :=
  ∃ (k : ℕ) (a b m : ℂ → ℂ), AnalyticAt ℂ a (e p) ∧ AnalyticAt ℂ b (e p) ∧
    a (e p) ≠ 0 ∧ b (e p) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (e p), m z ≠ 0 ∧ F (e.symm z) = m z * (z-e p)^k * a z ∧
      G (e.symm z) = m z * (z-e p)^k * b z

/-- Cancel the common zeros and the common multiplier. The resulting quotient
is holomorphic in one open chart around every point. -/
theorem analytic_ratio_of_same_order (F G : Y → ℂ)
    (localData : ∀ p : Y, ∃ e : OpenPartialHomeomorph Y ℂ,
      p ∈ e.source ∧ SameOrderAt e p F G) :
    ∃ R : Y → ℂ, (∀ p, F p = R p * G p) ∧
      ∀ p : Y, ∃ e : OpenPartialHomeomorph Y ℂ,
        p ∈ e.source ∧ AnalyticAt ℂ (R ∘ e.symm) (e p) := by
  choose e he hl using localData
  unfold SameOrderAt at hl
  choose k a b m ha hb _ nb hfg using hl
  let R : Y → ℂ := fun p => a p (e p p) / b p (e p p)
  have factor (p : Y) : F p = R p * G p := by
    have h := (hfg p).self_of_nhds
    rw [(e p).left_inv (he p)] at h
    rw [h.2.1,h.2.2, mul_left_comm (R p), div_mul_cancel₀ _ (nb p)]
  refine ⟨R,factor,?_⟩
  intro p
  refine ⟨e p,he p, ((ha p).div (hb p) (nb p)).congr ?_⟩
  filter_upwards [hfg p, (hb p).continuousAt.eventually_ne (nb p)] with z hz hn
  change a p z / b p z = R ((e p).symm z)
  by_cases hz' : z = e p p
  · rw [hz',(e p).left_inv (he p)]
  · have eq := factor ((e p).symm z)
    rw [hz.2.1,hz.2.2,mul_left_comm (R _)] at eq
    exact (div_eq_iff hn).mpr (mul_left_cancel₀
      (mul_ne_zero hz.1 (pow_ne_zero _ (sub_ne_zero.mpr hz'))) eq)

variable [CompactSpace Y] [ConnectedSpace Y]

/-- Maximum modulus applied at the full maximal-value locus shows constancy.
The local chart may depend on the point. -/
theorem constant_of_analytic_charts (R : Y → ℂ)
    (charts : ∀ p : Y, ∃ e : OpenPartialHomeomorph Y ℂ,
      p ∈ e.source ∧ AnalyticAt ℂ (R ∘ e.symm) (e p)) (p q : Y) : R p = R q := by
  have hc : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨e,he,h⟩ := charts x
    have hh := h.continuousAt
    change map (R ∘ e.symm) (𝓝 (e x)) ≤ 𝓝 (R (e.symm (e x))) at hh
    rw [← map_map, e.symm_map_nhds_eq he, e.left_inv he] at hh
    exact hh
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have hopen : IsOpen {y | R y = R x} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change R y = R x at hy
    obtain ⟨e,he,h⟩ := charts y
    have hmax : IsLocalMax (norm ∘ (R ∘ e.symm)) (e y) := by
      apply Eventually.of_forall
      intro z
      change ‖R (e.symm z)‖ ≤ ‖R (e.symm (e y))‖
      rw [e.left_inv he,hy]
      exact hx (mem_univ _)
    have hconst := Complex.eventually_eq_of_isLocalMax_norm
      (h.eventually_analyticAt.mono fun _ hw => hw.differentiableAt) hmax
    apply (e.eventually_nhds' (fun z => R z = R x) he).mp
    simpa only [Function.comp_apply,e.left_inv he,hy] using hconst
  have closed : IsClosed {y | R y = R x} := isClosed_eq hc continuous_const
  have all := IsClopen.eq_univ ⟨closed,hopen⟩ ⟨x,rfl⟩
  have eq (z : Y) : R z = R x := show z ∈ {y | R y = R x} by rw [all]; exact mem_univ _
  exact (eq p).trans (eq q).symm

/-- The factor is fixed by one marked point away from the zero divisor. -/
theorem proportional_of_same_order (F G : Y → ℂ)
    (localData : ∀ p : Y, ∃ e : OpenPartialHomeomorph Y ℂ,
      p ∈ e.source ∧ SameOrderAt e p F G)
    (p₀ : Y) (c : ℂ) (hne : G p₀ ≠ 0) (hnorm : F p₀ = c * G p₀) :
    ∀ p, F p = c * G p := by
  obtain ⟨R,hr,hcharts⟩ := analytic_ratio_of_same_order F G localData
  have eq : R p₀ = c := mul_right_cancel₀ hne ((hr p₀).symm.trans hnorm)
  intro p
  rw [hr p, constant_of_analytic_charts R hcharts p p₀, eq]

end PolygonLift.Theta

#print axioms PolygonLift.Theta.proportional_of_same_order
