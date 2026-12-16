module
public import BoundaryLift
public import RegularCover
public import RegularConformal

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-! Reconstruction from inverse branches on one cut tile. -/
@[expose] public section
open Set Topology Filter
noncomputable section
namespace PolygonLift

/-- Think of X as the sphere, h as signed height, and σ as reflection.
K is a closed tile with distinct banks of the cuts. D is its connected interior.
Only the branches over the upper tile are supplied. -/
structure Atlas (X K : Type) [TopologicalSpace X] [TopologicalSpace K] (d : ℕ) where
  h : C(X, ℝ)
  σ : C(X, X)
  inv : ∀ x, σ (σ x) = x
  neg : ∀ x, h (σ x) = -h x
  fixed : ∀ x, h x = 0 → σ x = x
  R : C(X, X)
  realMap : ∀ x, R (σ x) = σ (R x)
  openMap : IsOpenMap R
  S : C(K, X)
  D : Set K
  base : K → K
  base_local : ∀ u, ∀ᶠ v in 𝓝 u, base v = base u
  conn : ∀ u ∈ D, ∃ E ⊆ D, IsPreconnected E ∧ u ∈ E ∧ base u ∈ E
  dense : Dense D
  upper : ∀ u ∈ D, 0 < h (S u)
  interior_fibre : ∀ u ∈ D, ∀ v, S u = S v → u = v
  target_dense : Dense (S '' D ∪ σ '' (S '' D))
  branch : Fin d → C(K, X)
  rightInv : ∀ i u, u ∈ D → R (branch i u) = S u
  distinct : ∀ u ∈ D, Function.Injective (fun i => branch i u)
  complete : ∀ u ∈ D, ∀ x, R x = S u → ∃ i, branch i u = x

namespace Atlas
variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K] {d : ℕ}
variable (A : Atlas X K d)

abbrev Half := {x : X // 0 ≤ A.h x}

def fold (x : X) : X := if 0 ≤ A.h x then x else A.σ x

theorem fold_cont : Continuous A.fold :=
  continuous_id.if_le A.σ.continuous continuous_const A.h.continuous
    (fun x hx => (A.fixed x hx.symm).symm)

theorem fold_nonneg (x : X) : 0 ≤ A.h (A.fold x) := by
  unfold fold
  split
  · assumption
  · rw [A.neg]
    exact neg_nonneg.mpr (le_of_not_ge ‹_›)

theorem fold_reflect (x : X) : A.fold (A.σ x) = A.fold x := by
  unfold fold
  rw [A.neg, A.inv]
  rcases lt_trichotomy (A.h x) 0 with h|h|h
  · rw [ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right (not_le.mpr h)]
  · rw [A.fixed x h]; simp
  · rw [ite_eq_right (not_le.mpr (neg_neg_of_pos h)), ite_eq_left h.le]

def project : C(Fin d × K, A.Half) where
  toFun p := ⟨A.fold (A.branch p.1 p.2), A.fold_nonneg _⟩
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun i =>
    (A.fold_cont.comp (A.branch i).continuous).subtype_mk _

theorem off_axis (i : Fin d) {u : K} (hu : u ∈ A.D) :
    A.h (A.branch i u) ≠ 0 := by
  intro h
  have he := A.realMap (A.branch i u)
  rw [A.fixed _ h, A.rightInv i u hu] at he
  have e := congrArg A.h he
  rw [A.neg] at e
  have hp := A.upper u hu
  exact (not_lt.mpr e.le) (lt_trans (neg_neg_of_pos hp) hp)

/-- The selected side cannot change inside a tile. -/
theorem same_side (i : Fin d) {u : K} (hu : u ∈ A.D) :
    0 ≤ A.h (A.branch i u) ↔ 0 ≤ A.h (A.branch i (A.base u)) := by
  obtain ⟨E,sub,conn,h1,h2⟩ := A.conn u hu
  have iv : ∀ v ∈ E, ∀ w ∈ E, A.h (A.branch i v) ≤ 0 →
      0 ≤ A.h (A.branch i w) → False := by
    intro v hv w hw hv' hw'
    obtain ⟨x, hx, e⟩ := conn.intermediate_value hv hw
      (A.h.continuous.comp (A.branch i).continuous).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hv', hw'⟩)
    exact A.off_axis i (sub hx) e
  exact ⟨fun h => le_of_not_gt (fun he => iv _ h2 _ h1 he.le h),
         fun h => le_of_not_gt (fun he => iv _ h1 _ h2 he.le h)⟩

/-- Values on the tiles are defined without using the quotient map or R. -/
def value (p : Fin d × K) : X :=
  if 0 ≤ A.h (A.branch p.1 (A.base p.2)) then A.S p.2 else A.σ (A.S p.2)

variable [T2Space X]

theorem on_tile (p : Fin d × K) : A.R (A.project p).val = A.value p := by
  obtain ⟨i,u⟩ := p
  have cont : Continuous (fun v => A.value (i,v)) := by
    rw [continuous_iff_continuousAt]
    intro u
    let V : K → X := if 0 ≤ A.h (A.branch i (A.base u)) then A.S else A.σ ∘ A.S
    have hc : Continuous V := by
      unfold V
      split
      · exact A.S.continuous
      · exact A.σ.continuous.comp A.S.continuous
    apply hc.continuousAt.congr
    filter_upwards [A.base_local u] with v hv
    simp only [V, value, hv, ite_apply, Function.comp_apply]
  have hclosed := isClosed_eq
    (A.R.continuous.comp (A.fold_cont.comp (A.branch i).continuous)) cont
  apply closure_minimal _ hclosed (A.dense u)
  intro v hv
  change A.R (A.fold (A.branch i v)) = A.value (i,v)
  simp only [fold, value, A.same_side i hv]
  split
  · exact A.rightInv i v hv
  · rw [A.realMap, A.rightInv i v hv]

/-- Gluing identifies no point of the open tile with any other point. -/
theorem interior_unique {p q : Fin d × K} (hp : p.2 ∈ A.D)
    (e : A.project p = A.project q) : p = q := by
  have eq := congrArg Subtype.val e
  change A.fold (A.branch p.1 p.2) = A.fold (A.branch q.1 q.2) at eq
  have ri (i : Fin d) (u : K) : A.R (A.branch i u) = A.S u :=
    closure_minimal (fun v hv => A.rightInv i v hv)
      (isClosed_eq (A.R.continuous.comp (A.branch i).continuous) A.S.continuous) (A.dense u)
  have nn (v : K) : 0 ≤ A.h (A.S v) :=
    closure_minimal (fun w hw => (A.upper w hw).le)
      (isClosed_le continuous_const (A.h.continuous.comp A.S.continuous)) (A.dense v)
  have bad (h : A.branch p.1 p.2 = A.σ (A.branch q.1 q.2)) : False := by
    have hh := congrArg A.R h
    rw [A.realMap, ri, ri] at hh
    have ht := A.upper p.2 hp
    rw [hh, A.neg] at ht
    exact (not_lt.mpr (neg_nonpos.mpr (nn q.2))) ht
  have good (h : A.branch p.1 p.2 = A.branch q.1 q.2) : p = q := by
    have hh := congrArg A.R h
    rw [ri, ri] at hh
    have he := A.interior_fibre _ hp _ hh
    apply Prod.ext _ he
    apply A.distinct _ hp
    exact h.trans (congrArg (A.branch q.1) he.symm)
  unfold fold at eq
  split at eq <;> split at eq
  · exact good eq
  · exact (bad eq).elim
  · have t := congrArg A.σ eq
    rw [A.inv] at t
    exact (bad t).elim
  · have t := congrArg A.σ eq
    rw [A.inv, A.inv] at t
    exact good t

/-- The surface identifies points precisely when the chosen inverse branches agree. -/
abbrev Surface := Quotient (Setoid.ker A.project)

/-- Descend the functions on the individual tiles to the quotient. -/
def L : A.Surface → X := Quotient.lift A.value (by
  intro p q eq
  change A.project p = A.project q at eq
  rw [← A.on_tile, ← A.on_tile, eq])

@[simp] theorem L_mk (p : Fin d × K) :
    A.L (Quotient.mk (Setoid.ker A.project) p) = A.value p := rfl

variable [CompactSpace K]

/-- Every point, including seam and branch points, is reached. -/
theorem onto : Function.Surjective A.project := by
  let f : Fin d × K → X := fun p => (A.project p).val
  have closed : IsClosed (range f) :=
    (isCompact_range (continuous_subtype_val.comp A.project.continuous)).isClosed
  have main (x : X) (hx : A.R x ∈ A.S '' A.D) : A.fold x ∈ range f := by
    obtain ⟨u, hu, e⟩ := hx
    obtain ⟨i, hi⟩ := A.complete u hu x e.symm
    exact ⟨(i,u), congrArg A.fold hi⟩
  have all : ∀ x, A.fold x ∈ range f := by
    intro x
    apply closure_minimal _ (closed.preimage A.fold_cont)
      ((A.target_dense.preimage A.openMap) x)
    intro z hz
    change A.fold z ∈ range f
    rcases hz with hz | ⟨y, hy, he⟩
    · exact main z hz
    · rw [← A.fold_reflect z]
      apply main
      rw [A.realMap, ← he, A.inv]
      exact hy
  intro x
  obtain ⟨p,hp⟩ := all x.val
  exact ⟨p, Subtype.ext (hp.trans (ite_eq_left x.property))⟩

def Xmap : A.Surface ≃ₜ A.Half :=
  (A.project.continuous.isClosedMap.isQuotientMap A.project.continuous A.onto).homeomorph

theorem on_surface (p : A.Surface) : A.L p = A.R (A.Xmap p).val := by
  induction p using Quotient.inductionOn with
  | _ p => exact (A.on_tile p).symm

theorem continuous_L : Continuous A.L := by
  rw [funext A.on_surface]
  exact A.R.continuous.comp (continuous_subtype_val.comp A.Xmap.continuous)

/-- The factorisation on the entire closed hemisphere, not just regular values. -/
theorem reconstruction (x : A.Half) : A.R x.val = A.L (A.Xmap.symm x) := by
  rw [A.on_surface, A.Xmap.apply_symm_apply]

section
variable [CompactSpace X]
omit [CompactSpace K]

/-- Over a connected regular arc the gluing cannot switch partners.
Equality at one parameter implies equality everywhere along that arc. -/
theorem seam {I : Type} [TopologicalSpace I] [PreconnectedSpace I]
    (p q : C(I, Fin d × K)) (same : ∀ t, A.value (p t) = A.value (q t))
    (reg : RegularOver A.R (range (A.value ∘ p)))
    (t₀ : I) (start : A.project (p t₀) = A.project (q t₀)) :
    ∀ t, A.project (p t) = A.project (q t) := by
  let U := range (A.value ∘ p)
  have cov := (regularCover A.R.continuous reg).isCoveringMap_restrictPreimage
  let a : I → (A.R ⁻¹' U) := fun t => ⟨(A.project (p t)).val, t, (A.on_tile _).symm⟩
  let b : I → (A.R ⁻¹' U) := fun t =>
    ⟨(A.project (q t)).val, t, (same t).trans (A.on_tile _).symm⟩
  have ha : Continuous a :=
    (continuous_subtype_val.comp (A.project.continuous.comp p.continuous)).subtype_mk _
  have hb : Continuous b :=
    (continuous_subtype_val.comp (A.project.continuous.comp q.continuous)).subtype_mk _
  have eq : a = b := by
    refine cov.eq_of_comp_eq ha hb ?_ t₀ (Subtype.ext (congrArg (fun x : A.Half => x.val) start))
    funext t
    exact Subtype.ext ((A.on_tile _).trans ((same t).trans (A.on_tile _).symm))
  exact fun t => Subtype.ext (congrArg (fun x : (A.R ⁻¹' U) => x.val) (congrFun eq t))

end
end Atlas
/-- Uniformisation of the *open* tile by lifting. A single enumerated fibre
at a base point suffices to enumerate all fibres of the slit tile. -/
theorem openBranches {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] {d : ℕ}
    (R : X → X) (s : C(U, X)) (base : U)
    (cov : IsCoveringMapOn R (range s))
    (index : Fin d ≃ {x // R x = s base}) :
    ∃ B : Fin d → C(U, X), (∀ i u, R (B i u) = s u) ∧
      (∀ u, Function.Injective (fun i => B i u)) ∧
      ∀ u x, R x = s u → ∃ i, B i u = x := by
  have all := fun (i : Fin d) =>
    (cov.existsUnique_continuousMap_lifts s (index i).property
      (fun a => mem_range_self a)).exists
  choose B hB using all
  have uniq {f g : C(U, X)} {u : U} (hf : R ∘ f = s) (hg : R ∘ g = s)
      (e : f u = g u) : f = g := by
    have hu : R (g u) = s u := congrFun hg u
    exact (cov.existsUnique_continuousMap_lifts s hu
      (fun a => mem_range_self a)).unique ⟨e,hf⟩ ⟨rfl,hg⟩
  refine ⟨B, fun i u => congrFun (hB i).2 u, ?_, ?_⟩
  · intro u i j eq
    have ee := uniq (hB i).2 (hB j).2 (u := u) eq
    apply index.injective
    apply Subtype.ext
    rw [← (hB i).1, ← (hB j).1, ee]
  · intro u x hx
    obtain ⟨f, ⟨he,hf⟩, _⟩ :=
      cov.existsUnique_continuousMap_lifts s hx (fun a => mem_range_self a)
    obtain ⟨i,hi⟩ := index.surjective ⟨f base, congrFun hf base⟩
    have eq := uniq (hB i).2 hf (u := base) ((hB i).1.trans (congrArg Subtype.val hi))
    exact ⟨i, eq.symm ▸ he⟩

/-- Lift one component independently. Its image need not be dense. -/
theorem panelBranches {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace X] [T2Space X] {d : ℕ} (R : C(X, X))
    (S : C(K, X)) (D : Set K) [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (base : D) (dense : Dense D)
    (reg : RegularOver R (S '' D))
    (index : Fin d ≃ {x // R x = S base})
    (finite : ∀ t, (R ⁻¹' {t}).Finite)
    (traces : ConnectedTraces D) :
    ∃ B : Fin d → C(K, X), (∀ i u, u ∈ D → R (B i u) = S u) ∧
      (∀ u ∈ D, Function.Injective (fun i => B i u)) ∧
      ∀ u ∈ D, ∀ x, R x = S u → ∃ i, B i u = x := by
  have cov := regularCover R.continuous reg
  let s : C(D, X) := ⟨fun u => S u, S.continuous.comp continuous_subtype_val⟩
  have er : range s = S '' D := by
    ext x
    exact ⟨fun ⟨u,hu⟩ => ⟨u.val,u.property,hu⟩,
           fun ⟨u,hu,e⟩ => ⟨⟨u,hu⟩,e⟩⟩
  rw [← er] at cov
  have ex := openBranches R s base cov (d := d) index
  let B := ex.choose
  have spec := ex.choose_spec
  let extB := fun i => (extendLift R S finite dense traces (B i) (spec.1 i)).exists
  let Cb := fun i => (extB i).choose
  have cb (i : Fin d) (u : D) : Cb i u.val = B i u := (extB i).choose_spec.1 u
  refine ⟨Cb, ?_, ?_, ?_⟩
  · intro i u hu
    rw [cb i ⟨u,hu⟩]
    exact spec.1 i ⟨u,hu⟩
  · intro u hu i j eq
    apply spec.2.1 ⟨u,hu⟩
    exact (cb i ⟨u,hu⟩).symm.trans (eq.trans (cb j ⟨u,hu⟩))
  · intro u hu x hx
    obtain ⟨i,hi⟩ := spec.2.2 ⟨u,hu⟩ x hx
    exact ⟨i,(cb i ⟨u,hu⟩).trans hi⟩

/-- Construct the atlas from regularity over the open tile, finite fibres,
one enumerated fibre and the topology of the separated banks. -/
noncomputable def fromCover {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace X] [T2Space X]
    {d : ℕ} (h : C(X, ℝ)) (σ R : C(X, X))
    (inv : ∀ x, σ (σ x) = x) (neg : ∀ x, h (σ x) = -h x)
    (fixed : ∀ x, h x = 0 → σ x = x)
    (realMap : ∀ x, R (σ x) = σ (R x)) (openMap : IsOpenMap R)
    (S : C(K, X)) (D : Set K) [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (base : D) (dense : Dense D)
    (upper : ∀ u ∈ D, 0 < h (S u))
    (interior_fibre : ∀ u ∈ D, ∀ v, S u = S v → u = v)
    (target_dense : Dense (S '' D ∪ σ '' (S '' D)))
    (reg : RegularOver R (S '' D))
    (index : Fin d ≃ {x // R x = S base})
    (finite : ∀ t, (R ⁻¹' {t}).Finite)
    (traces : ConnectedTraces D) : Atlas X K d := by
  let ex := panelBranches R S D base dense reg index finite traces
  refine ⟨h, σ, inv, neg, fixed, R, realMap, openMap, S, D, fun _ => base.val,
    fun _ => Eventually.of_forall (fun _ => rfl), ?_, dense, upper, interior_fibre,
    target_dense, ex.choose, ex.choose_spec.1, ex.choose_spec.2.1, ex.choose_spec.2.2⟩
  exact fun u hu => ⟨D, Subset.rfl, isPreconnected_iff_preconnectedSpace.mpr inferInstance,
    hu, base.property⟩

end PolygonLift

#print axioms PolygonLift.fromCover
#print axioms PolygonLift.Atlas.seam

#print axioms PolygonLift.Atlas.interior_unique
#print axioms PolygonLift.Atlas.continuous_L
#print axioms PolygonLift.Atlas.reconstruction
