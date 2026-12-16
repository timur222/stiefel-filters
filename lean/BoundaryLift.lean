module
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
@[expose] public section
open Set Filter Topology
namespace PolygonLift

/-- Small neighborhoods in the completed tile have connected traces on
the open tile. In particular a pair of opposite banks is not conflated. -/
def ConnectedTraces {K : Type} [TopologicalSpace K] (D : Set K) : Prop :=
  ∀ x : K, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧
    IsPreconnected ((Subtype.val : D → K) ⁻¹' V)

variable {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {D : Set K}

/-- A continuous inverse branch has a limit at each separate point of the cut boundary.
This includes ramified fibres and does not assume that the inverse extends locally
as a holomorphic function across a branch value. -/
theorem lift_limit (R : C(X, X)) (S : C(K, X))
    (finite : ∀ t, (R ⁻¹' {t}).Finite) (dense : Dense D)
    (traces : ConnectedTraces D) (f : C(D, X)) (lift : ∀ u : D, R (f u) = S u)
    (x : K) : ∃ z, Tendsto f (comap Subtype.val (𝓝 x)) (𝓝 z) := by
  let F := comap (Subtype.val : D → K) (𝓝 x)
  have : F.NeBot := dense.isDenseInducing_val.comap_nhds_neBot x
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map f F)
  refine ⟨z, tendsto_def.mpr ?_⟩
  intro O hO
  -- Separate z from the rest of the finite fibre and from outside O.
  let bad := ((R ⁻¹' {S x}) \ {z}) ∪ (interior O)ᶜ
  have hc : IsCompact bad :=
    ((finite (S x)).sdiff.isCompact).union isOpen_interior.isClosed_compl.isCompact
  have hn : z ∉ bad := by
    rintro (⟨_,h⟩ | h)
    · exact h rfl
    · exact h (mem_interior_iff_mem_nhds.mpr hO)
  obtain ⟨W,V,hw,hv,sub,hzv,dis⟩ := hc.separation_of_notMem hn
  have small : V ⊆ O := by
    intro y hy
    apply interior_subset
    by_contra h
    exact disjoint_left.mp dis (sub (Or.inr h)) hy
  -- Closedness of R keeps all nearby fibres in V ∪ W.
  have ho : IsOpen (R '' (V ∪ W)ᶜ)ᶜ :=
    (R.continuous.isClosedMap _ (hv.union hw).isClosed_compl).isOpen_compl
  have hgood : S x ∈ (R '' (V ∪ W)ᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    by_cases ey : y = z
    · exact hy (Or.inl (ey.symm ▸ hzv))
    · exact hy (Or.inr (sub (Or.inl ⟨he,ey⟩)))
  obtain ⟨U,hU,inside,pc⟩ :=
    traces x _ ((ho.preimage S.continuous).mem_nhds hgood)
  let A := (Subtype.val : D → K) ⁻¹' U
  have cover : f '' A ⊆ V ∪ W := by
    rintro _ ⟨u,hu,rfl⟩
    by_contra hh
    exact inside hu ⟨f u,hh,lift u⟩
  have ha : A ∈ F := mem_comap.mpr ⟨U,hU,Subset.rfl⟩
  have freq : ∃ᶠ u in F, f u ∈ V :=
    mapClusterPt_iff_frequently.mp hz _ (hv.mem_nhds hzv)
  obtain ⟨u,hu,hu'⟩ := (freq.and_eventually (eventually_mem_set.mpr ha)).exists
  have onlyV : f '' A ⊆ V :=
    (pc.image f f.continuous.continuousOn).subset_left_of_subset_union
      hv hw dis.symm cover ⟨f u, ⟨u,hu',rfl⟩,hu⟩
  exact mem_of_superset ha (fun y hy => small (onlyV ⟨y,hy,rfl⟩))

/-- Unique continuous extension to the completed tile. -/
theorem extendLift (R : C(X, X)) (S : C(K, X))
    (finite : ∀ t, (R ⁻¹' {t}).Finite) (dense : Dense D)
    (traces : ConnectedTraces D) (f : C(D, X)) (lift : ∀ u : D, R (f u) = S u) :
    ∃! g : C(K, X), (∀ u : D, g u = f u) ∧ (∀ x, R (g x) = S x) := by
  let g : C(K, X) :=
    ⟨dense.extend f, dense.continuous_extend (lift_limit R S finite dense traces f lift)⟩
  have h : ∀ u : D, g u = f u := dense.extend_eq f.continuous
  refine ⟨g, ⟨h, ?_⟩, ?_⟩
  · intro x
    apply closure_minimal _ (isClosed_eq (R.continuous.comp g.continuous) S.continuous)
      (dense x)
    exact fun y hy => (congrArg R (h ⟨y,hy⟩)).trans (lift ⟨y,hy⟩)
  · intro g' hg'
    ext x
    apply closure_minimal _ (isClosed_eq g'.continuous g.continuous) (dense x)
    exact fun y hy => (hg'.1 ⟨y,hy⟩).trans (h ⟨y,hy⟩).symm

/-- It suffices that the completed tile have a model in a normed real space
with convex open part. The embedding need not be the map into the slit plane. -/
theorem connectedTraces_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : K → E} (hj : IsInducing j) (convex : Convex ℝ (j '' D)) :
    ConnectedTraces D := by
  intro x U hU
  rw [hj.nhds_eq_comap] at hU
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let B := Metric.ball (j x) r
  refine ⟨j ⁻¹' B, hj.continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr), (preimage_mono hball).trans hsub, ?_⟩
  apply (hj.comp (IsInducing.subtypeVal : IsInducing (Subtype.val : D → K))).isPreconnected_image.mp
  have eq : (j ∘ (Subtype.val : D → K)) '' (Subtype.val ⁻¹' (j ⁻¹' B)) = j '' D ∩ B := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u.val,u.property,rfl⟩,hu⟩
    · rintro ⟨⟨u,hu,rfl⟩,hy⟩
      exact ⟨⟨u,hu⟩,hy,rfl⟩
  rw [eq]
  exact (convex.inter (convex_ball _ _)).isPreconnected

end PolygonLift
#print axioms PolygonLift.connectedTraces_of_convex

#print axioms PolygonLift.extendLift
