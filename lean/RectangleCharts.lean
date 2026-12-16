module
public import SurfaceCharts
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Compatibility with the ordinary Euclidean coordinate on a rectangle
and its reflected copy. The map p can be any continuous local parametrisation
of a column, in particular the inverse of its affine coordinate map. -/
@[expose] public section
open Set Topology Filter
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction.HalfTile

variable (H : HalfTile) (F : RealFraction) (G : Grid (H.cuts F))

theorem lifted_coordinate (i : G.ι) (k : Fin F.degree) (p : ℂ → ModelSq) {u s : ℂ}
    (hc : ContinuousAt p u) (hp : p u ∈ modelInt)
    (hd : HasDerivAt (fun z => planeChart (H.S (G.col i (p z)))) s u) (hs : s ≠ 0) :
    let A := H.columns F G
    let x := fun z => planeChart (A.project (k,i,p z)).val
    if 0 ≤ sphereHeight (A.branch k (i,p u)) then
      DifferentiableAt ℂ x u ∧ deriv x u ≠ 0 ∧ ConformalAt x u
    else
      DifferentiableAt ℂ (x ∘ conj) (conj u) ∧ deriv (x ∘ conj) (conj u) ≠ 0 ∧
        ConformalAt (x ∘ conj) (conj u) := by
  intro A x
  let B := fun z => A.branch k (i,p z)
  let b := fun z => planeChart (B z)
  have hcB : ContinuousAt B u :=
    (A.branch k).continuous.continuousAt.comp (continuousAt_const.prodMk_nhds hc)
  have ri (v : ModelSq) : F.R (A.branch k (i,v)) = H.S (G.col i v) := by
    apply closure_minimal (s := modelInt)
      (t := {w | F.R (A.branch k (i,w)) = H.S (G.col i w)}) _ _ (model_dense v)
    · exact fun w hw => A.rightInv k _ ⟨mem_univ _,hw⟩
    · exact isClosed_eq (F.sphereMap.continuous.comp ((A.branch k).continuous.comp
        (continuous_const.prodMk continuous_id))) (H.S.continuous.comp (G.col i).continuous)
  have safe : F.R (B u) ∉ F.excluded := by
    change F.R (A.branch k (i,p u)) ∉ _
    rw [ri]
    exact H.safe F G i _ hp
  have hm : B u ∈ planeChart.source := by
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp (F.finite_point safe)
    rw [← hw]
    exact coe_mem_planeChart w
  have he : ∀ᶠ z in 𝓝 u, (↑(b z) : SphereC) = B z :=
    (hcB.eventually (planeChart.open_source.eventually_mem hm)).mono fun _ hz =>
      planeChart.left_inv hz
  have h0 := he.self_of_nhds
  obtain ⟨r,dr,nr⟩ := F.regular_derivative (z := b u) (by rwa [h0])
  have eq : F.planar ∘ b =ᶠ[𝓝 u] fun z => planeChart (H.S (G.col i (p z))) := by
    filter_upwards [he] with z hz
    change planeChart (F.R (↑(b z))) = _
    rw [hz]
    exact congrArg planeChart (ri _)
  have db := HasDerivAt.of_comp_left ((planeChart.continuousAt hm).comp hcB) dr hd nr eq
  have hne := div_ne_zero hs nr
  have hh : ContinuousAt (fun z => sphereHeight (B z)) u :=
    sphereHeight.continuous.continuousAt.comp hcB
  have off : sphereHeight (B u) ≠ 0 := A.off_axis k (u := (i,p u)) ⟨mem_univ _,hp⟩
  split
  next h =>
    have et : x =ᶠ[𝓝 u] b := by
      filter_upwards [hh.eventually (lt_mem_nhds (lt_of_le_of_ne h off.symm))] with z hz
      change planeChart (if 0 ≤ sphereHeight (B z) then B z else sphereConj (B z)) = b z
      rw [ite_eq_left (le_of_lt hz)]
    have d : HasDerivAt x (s/r) u := db.congr_of_eventuallyEq et
    have n : deriv x u ≠ 0 := by rw [d.deriv]; exact hne
    exact ⟨d.differentiableAt,n,d.differentiableAt.conformalAt n⟩
  next h =>
    have et : x =ᶠ[𝓝 u] conj ∘ b := by
      filter_upwards [hh.eventually (gt_mem_nhds (lt_of_not_ge h)), he] with z hz hw
      change planeChart (if 0 ≤ sphereHeight (B z) then B z else sphereConj (B z)) = conj (b z)
      rw [ite_eq_right (not_le.mpr hz), ← hw, sphereConj_coe, planeChart_coe]
    have ct : Tendsto (conj : ℂ → ℂ) (𝓝 (conj u)) (𝓝 u) := by
      have c : Continuous (conj : ℂ → ℂ) := Complex.conjCLE.continuous
      simpa using (c.tendsto (conj u))
    have d : HasDerivAt (x ∘ conj) (conj (s/r)) (conj u) :=
      db.conj_conj.congr_of_eventuallyEq (et.comp_tendsto ct)
    have n : deriv (x ∘ conj) (conj u) ≠ 0 := by rw [d.deriv]; simpa using hne
    exact ⟨d.differentiableAt,n,d.differentiableAt.conformalAt n⟩

end PolygonLift.RealFraction.HalfTile

#print axioms PolygonLift.RealFraction.HalfTile.lifted_coordinate
