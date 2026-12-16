module
public import RationalTiles
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
open Set Filter Topology
noncomputable section
namespace PolygonLift.RealFraction

abbrev ModelSq := ↥(Icc (0:ℝ) 1) × ↥(Icc (0:ℝ) 1)
def modelInt : Set ModelSq := {x | x.1.val ∈ Ioo (0:ℝ) 1 ∧ x.2.val ∈ Ioo (0:ℝ) 1}

private def plane : ModelSq → ℝ × ℝ := Prod.map Subtype.val Subtype.val
private def box := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)

private theorem plane_embed : IsEmbedding plane :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

private theorem image_box : plane '' modelInt = box := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z,hz,h⟩
    rw [← h]
    exact hz
  · rintro ⟨hx,hy⟩
    exact ⟨(⟨x,Ioo_subset_Icc_self hx⟩,⟨y,Ioo_subset_Icc_self hy⟩),⟨hx,hy⟩,rfl⟩

private theorem box_convex : Convex ℝ box :=
  (convex_Ioo (0:ℝ) 1).prod (convex_Ioo 0 1)

private theorem range_box : range (plane ∘ (Subtype.val : modelInt → ModelSq)) = box := by
  rw [range_comp, Subtype.range_val, image_box]

private def modelHomeo : modelInt ≃ₜ box :=
  (plane_embed.comp IsEmbedding.subtypeVal).toHomeomorph.trans (.setCongr range_box)

theorem model_nonempty : Nonempty modelInt :=
  ⟨modelHomeo.symm ⟨(1/2,1/2), by norm_num [box]⟩⟩

theorem model_simply : SimplyConnectedSpace modelInt := by
  let _ : ContractibleSpace box :=
    box_convex.contractibleSpace ⟨(1/2,1/2), by norm_num [box]⟩
  let _ := modelHomeo.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

theorem model_locally : LocallyPathConnectedSpace modelInt := by
  let _ := box_convex.locallyPathConnectedSpace _
  exact modelHomeo.symm.locallyPathConnectedSpace

theorem model_dense : Dense modelInt := by
  intro x
  rw [plane_embed.isInducing.closure_eq_preimage_closure_image, image_box, box,
    closure_prod_eq, closure_Ioo zero_ne_one]
  exact ⟨x.1.property, x.2.property⟩

/-- At every boundary point the intersection of an ambient ball with
the open square is convex, hence preconnected. -/
theorem model_traces : ConnectedTraces modelInt := by
  intro x U hU
  rw [plane_embed.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨W,hW,hsub⟩ := hU
  obtain ⟨r, hr, hw⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨plane ⁻¹' Metric.ball (plane x) r,
    plane_embed.continuous.continuousAt (Metric.ball_mem_nhds _ hr),
    (preimage_mono hw).trans hsub, ?_⟩
  let j := plane ∘ (Subtype.val : modelInt → ModelSq)
  have hj : IsInducing j := plane_embed.isInducing.comp IsInducing.subtypeVal
  change IsPreconnected (j ⁻¹' Metric.ball (plane x) r)
  rw [← hj.isPreconnected_image, image_preimage_eq_inter_range, show range j = box from range_box]
  exact ((convex_ball _ _).inter box_convex).isPreconnected

end PolygonLift.RealFraction

#print axioms PolygonLift.RealFraction.model_simply
#print axioms PolygonLift.RealFraction.model_traces
