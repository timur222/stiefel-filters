module
public import JacobiPresentation

/-! Rescaling to arbitrary physical dimensions changes neither the tile
identifications nor the sphere values. -/
@[expose] public section
open Complex Topology Set
noncomputable section
namespace PolygonLift.RealFraction
open Theta

theorem any_dimensions (F : RealFraction) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ M : RectangleMap, M.width = a ∧ M.height = b ∧
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        ∀ z, M.S₀ z = planeChart (cell (I*((b/a:ℝ):ℂ)) 1 (ε*(z/(2*a)-1/4)))) ∧
      let A := M.toHalfTile.columns F (M.toHalfTile.grid F)
      F.Presents A.Xmap A.L := by
  obtain ⟨M,ε,he,hw,hh,_,hs⟩ := exists_theta_rectangle (div_pos hb ha)
    (s := 1) one_ne_zero (map_one _)
  have hn : (2*(a:ℂ)) ≠ 0 := by exact mul_ne_zero two_ne_zero (by exact_mod_cast ha.ne')
  have hp (p : ModelSq) : position a b p / (2*a) = position M.width M.height p := by
    rw [hw,hh,div_eq_iff hn]
    apply Complex.ext <;> simp [position] <;> field_simp
  let N : RectangleMap := {
    toHalfTile := M.toHalfTile
    width := a
    height := b
    width_pos := ha
    height_pos := hb
    injective := M.injective
    boundary := M.boundary
    S₀ := fun z => M.S₀ (z/(2*a))
    agrees := fun p h => by rw [hp]; exact M.agrees p h
    analytic := by
      intro p h
      obtain ⟨s,hd,hn'⟩ := M.analytic p h
      rw [← hp] at hd
      exact ⟨_,hd.comp (position a b p) ((hasDerivAt_id' _).div_const _),
        mul_ne_zero hn' (div_ne_zero one_ne_zero hn)⟩ }
  exact ⟨N,rfl,rfl,⟨ε,he,fun z => hs _⟩,N.representation F⟩

end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.any_dimensions
