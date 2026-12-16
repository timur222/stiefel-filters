module
public import StripGrid
public import SquareTopology

/-! Independent lifting on closed rectangular columns. The parameter space is
a disjoint union before gluing, so both banks of every cut remain distinct. -/
@[expose] public section
open Set Topology Filter
noncomputable section
namespace PolygonLift.RealFraction

/-- Only the topological data of the initial map of the uncut rectangle. -/
structure HalfTile where
  S : C(ModelSq, SphereC)
  upper : ∀ u ∈ modelInt, 0 < sphereHeight (S u)
  single : ∀ u ∈ modelInt, ∀ v, S u = S v → u = v
  total : ∀ t : SphereC, ∃ u : ModelSq, S u = t ∨ sphereConj (S u) = t

namespace HalfTile
variable (H : HalfTile) (F : RealFraction)

def cuts : Set ℝ :=
  (fun p : ModelSq => p.1.val) '' (modelInt ∩ H.S ⁻¹' F.excluded)

theorem cuts_finite : (H.cuts F).Finite := by
  apply Set.Finite.image
  apply Set.Finite.of_finite_image (f := H.S)
  · exact F.excluded_finite.subset (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
  · exact fun p hp q _ he => H.single p hp.1 q he

def grid := (grid_exists _ (H.cuts_finite F)).some

end HalfTile

namespace Grid
variable {B : Set ℝ} (G : Grid B)

instance : TopologicalSpace G.ι := ⊥
instance : DiscreteTopology G.ι := ⟨rfl⟩
instance : Finite G.ι := G.fin

def col (i : G.ι) : C(ModelSq, ModelSq) :=
  ⟨fun p => (G.map i p.1,p.2), ((G.map i).continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem col_int (i : G.ι) {x : ModelSq} (h : x ∈ modelInt) : G.col i x ∈ modelInt := by
  refine ⟨?_,h.2⟩
  change (G.map i x.1).val ∈ Ioo (0:ℝ) 1
  rw [G.map_eq]
  have w := sub_pos.mpr (G.lt i)
  constructor
  · linarith [G.lo_nonneg i, mul_pos h.1.1 w]
  · linarith [G.hi_le_one i, mul_pos (sub_pos.mpr h.1.2) w]

theorem col_single (i : G.ι) {x : ModelSq} (h : x ∈ modelInt)
    (j : G.ι) (y : ModelSq) (e : G.col i x = G.col j y) : (i,x) = (j,y) := by
  have t := G.single i x.1 h.1 j y.1 (congrArg Prod.fst e)
  have e2 := congrArg Prod.snd e
  exact Prod.ext t.1 (Prod.ext t.2 e2)

def flatten : C(G.ι × ModelSq, ModelSq) :=
  ⟨fun p => G.col p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (G.col i).continuous⟩

theorem full : Function.Surjective G.flatten := by
  rintro ⟨x,y⟩
  obtain ⟨i,t,e⟩ := G.onto x
  exact ⟨(i,t,y),Prod.ext e rfl⟩

def inside : Set (G.ι × ModelSq) := univ ×ˢ modelInt

theorem dense : Dense G.inside := dense_univ.prod model_dense

end Grid
namespace HalfTile
variable (H : HalfTile) (F : RealFraction) (G : Grid (H.cuts F))

theorem safe (i : G.ι) (p : ModelSq) (hp : p ∈ modelInt) :
    H.S (G.col i p) ∉ F.excluded :=
  fun h => G.avoids i p.1 hp.1 ⟨G.col i p,⟨G.col_int i hp,h⟩,rfl⟩

theorem filled :
    let T := H.S.comp G.flatten
    Dense (T '' G.inside ∪ sphereConj '' (T '' G.inside)) := by
  intro T x
  obtain ⟨u,h⟩ := H.total x
  obtain ⟨p,rfl⟩ := G.full u
  let U := T '' G.inside ∪ sphereConj '' (T '' G.inside)
  rcases h with rfl|rfl
  · exact closure_minimal (s := G.inside) (t := T ⁻¹' closure U)
      (fun z hz => subset_closure (Or.inl ⟨z,hz,rfl⟩))
      (isClosed_closure.preimage T.continuous) (G.dense p)
  · exact closure_minimal (s := G.inside) (t := (sphereConj ∘ T) ⁻¹' closure U)
      (fun z hz => subset_closure (Or.inr ⟨_,⟨z,hz,rfl⟩,rfl⟩))
      (isClosed_closure.preimage (sphereConj.continuous.comp T.continuous)) (G.dense p)

/-- The sheet labels can be chosen independently in every column. -/
def columns : Atlas SphereC (G.ι × ModelSq) F.degree := by
  letI := model_simply
  letI := model_locally
  let b := Classical.choice model_nonempty
  let ex := fun i : G.ι => panelBranches F.sphereMap (H.S.comp (G.col i)) modelInt
    b model_dense (F.regularOver (by rintro _ ⟨p,hp,rfl⟩; exact H.safe F G i p hp))
    (F.enumerate _ (H.safe F G i b b.property)) F.finite_fibre model_traces
  let branches : Fin F.degree → C(G.ι × ModelSq, SphereC) :=
    fun k => ⟨fun p => (ex p.1).choose k p.2,
      continuous_prod_of_discrete_left.mpr fun i => ((ex i).choose k).continuous⟩
  refine ⟨sphereHeight, sphereConj, sphereConj_inv, sphereHeight_neg, sphereConj_fixed,
    F.sphereMap, F.symmetry, F.isOpen, H.S.comp G.flatten, G.inside, fun p => (p.1,b.val),
    ?_, ?_, G.dense, ?_, ?_, H.filled F G, branches, ?_, ?_, ?_⟩
  · intro p
    have a : Tendsto (Prod.fst : G.ι × ModelSq → G.ι) (𝓝 p) (𝓝 p.1) := continuous_fst.continuousAt
    have e : ∀ᶠ q : G.ι × ModelSq in 𝓝 p, q.1 = p.1 :=
      a.eventually (show ∀ᶠ i in 𝓝 p.1, i = p.1 by simp [nhds_discrete])
    exact e.mono (fun _ h => Prod.ext h rfl)
  · rintro ⟨i,u⟩ hu
    let j : ModelSq → G.ι × ModelSq := fun x => (i,x)
    have hc : Continuous j := continuous_const.prodMk continuous_id
    have conn : IsPreconnected modelInt := isPreconnected_iff_preconnectedSpace.mpr inferInstance
    refine ⟨j '' modelInt, ?_, conn.image j hc.continuousOn, ⟨u,hu.2,rfl⟩, ⟨b,b.property,rfl⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_univ _,hx⟩
  · exact fun p hp => H.upper _ (G.col_int _ hp.2)
  · rintro ⟨i,u⟩ hu ⟨j,v⟩ he
    exact G.col_single i hu.2 j v (H.single _ (G.col_int i hu.2) _ he)
  · exact fun k p hp => (ex p.1).choose_spec.1 k p.2 hp.2
  · exact fun p hp => (ex p.1).choose_spec.2.1 p.2 hp.2
  · exact fun p hp => (ex p.1).choose_spec.2.2 p.2 hp.2

theorem columns_value (k : Fin F.degree) (i : G.ι) (p : ModelSq) :
    let A := H.columns F G
    A.L (Quotient.mk (Setoid.ker A.project) (k,i,p)) =
      if 0 ≤ sphereHeight (A.branch k (i,(Classical.choice model_nonempty).val)) then
          H.S (G.col i p) else sphereConj (H.S (G.col i p)) := rfl

theorem straight_reconstruction (x : {x : SphereC // 0 ≤ sphereHeight x}) :
    let A := H.columns F (H.grid F)
    F.R x.val = A.L (A.Xmap.symm x) :=
  (H.columns F (H.grid F)).reconstruction x

end HalfTile
end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.HalfTile.straight_reconstruction
