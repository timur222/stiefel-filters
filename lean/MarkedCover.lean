module
public import NormalizedPoints
public import ThetaCover
public import ThetaDirect
public import BranchParity

/-! Specialization to the normalization of a specific real fraction.
The finite point labels, involution, order of the theta functions and
the two set-theoretic projections are all determined by the input.
The remaining complex geometry is explicit in the hypotheses. -/
@[expose] public section
open Complex Set Matrix
open scoped OnePoint Classical
noncomputable section
namespace PolygonLift.Theta
open RealFraction ThetaLocus

structure RectangleData (F : RealFraction) (τ s a b : ℂ) : Prop where
  ht : 0 < τ.im
  hs : s ≠ 0
  corners : Corners τ s a b
  four : (endpoints a b).card = 4

theorem data_of_tolerance (F : RealFraction) {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    ∃ (h : ℝ) (s : ℂ) (M : RectangleMap),
      RectangleData F (I*h) s (↑(1-μ:ℝ)) (↑(1+μ:ℝ)) ∧
      F.JacobiPresentation M h s 1 ∧
      endpoints (↑(1-μ:ℝ)) (↑(1+μ:ℝ)) = toleranceCorners μ := by
  obtain ⟨h,s,M,hh,_,hs,_,pr,hn,hp,hq,hr⟩ := F.tolerance_presentation hμ hu
  have he : endpoints (↑(1-μ:ℝ)) (↑(1+μ:ℝ)) = toleranceCorners μ := by
    ext z
    rw [endpoints,toleranceCorners,show (-1-μ : ℝ) = -(1+μ) by ring,
      show (-1+μ : ℝ) = -(1-μ) by ring]
    simp only [Finset.mem_insert,Finset.mem_singleton,ofReal_neg]
    tauto
  exact ⟨h,s,M,⟨by simpa using hh,hs,⟨hp,hn,hq,hr⟩,by rw [he]; exact toleranceCorners_card hμ hu⟩,
    pr,he⟩

namespace RectangleData
variable {F : RealFraction} {τ s a b : ℂ}

variable (d : RectangleData F τ s a b)

def liftPoint (x : SphereC) : (CoverPoint F τ s a b) := (CoverPoint.onto d.ht d.hs F a b x).choose
theorem lift_eq (x : SphereC) : (d.liftPoint x).x = x :=
  (CoverPoint.onto d.ht d.hs F a b x).choose_spec
def invol : (CoverPoint F τ s a b) → (CoverPoint F τ s a b) := CoverPoint.swap d.ht d.hs

theorem fixed_iff (p : (CoverPoint F τ s a b)) : d.invol p = p ↔ p.x ∈ (F.branchSet (endpoints a b)) :=
  CoverPoint.fixed_iff d.ht d.hs d.corners p

def mark (o : (CoverPoint F τ s a b)) : ↥(Finset.erase (F.branchSet (endpoints a b)) o.x) ↪ (CoverPoint F τ s a b) where
  toFun j := d.liftPoint j.val
  inj' := by
    intro i j e
    have h := congrArg CoverPoint.x e
    simpa [lift_eq] using h

theorem mark_fixed (o : (CoverPoint F τ s a b)) (j : ↥(Finset.erase (F.branchSet (endpoints a b)) o.x)) : d.invol (d.mark o j) = d.mark o j := by
  rw [fixed_iff]
  change (d.liftPoint j.val).x ∈ (F.branchSet (endpoints a b))
  rw [lift_eq]
  exact Finset.mem_of_mem_erase j.property

theorem mark_ne (o : (CoverPoint F τ s a b)) (j : ↥(Finset.erase (F.branchSet (endpoints a b)) o.x)) : d.mark o j ≠ o := by
  intro h
  have e := congrArg CoverPoint.x h
  change (d.liftPoint j.val).x = o.x at e
  rw [lift_eq] at e
  exact (Finset.mem_erase.mp j.property).1 e

include d in
theorem label_count (o : (CoverPoint F τ s a b)) (ho : o.x ∈ (F.branchSet (endpoints a b))) :
    Fintype.card ↥(Finset.erase (F.branchSet (endpoints a b)) o.x) = 2*(F.branchGenus (endpoints a b))+1 := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem ho, (F.branch_genus d.four).1]
  omega

variable [TopologicalSpace (CoverPoint F τ s a b)] {T : Period (F.branchGenus (endpoints a b))} (U : TorusMap (CoverPoint F τ s a b) T)

def scheme (o : (CoverPoint F τ s a b)) (ho : o.x ∈ (F.branchSet (endpoints a b))) (base : U.abelMap o = 0)
    (inv : ∀ p, U.abelMap (d.invol p) = -U.abelMap p)
    (exist : ∀ v, ∃ D : Multiset (CoverPoint F τ s a b), D.card ≤ (F.branchGenus (endpoints a b)) ∧ abel U.abelMap D = v)
    (uniq : ∀ D E : Multiset (CoverPoint F τ s a b), D.card = (F.branchGenus (endpoints a b)) → Reduced o d.invol D →
      E.card = (F.branchGenus (endpoints a b)) → abel U.abelMap D = abel U.abelMap E → D = E)
    (V : U.Vanishing) (i j : ↥(Finset.erase (F.branchSet (endpoints a b)) o.x)) (hne : i ≠ j) :
    Scheme U o d.invol (d.mark o) :=
  Scheme.of_labels ⟨base,CoverPoint.swap_twice d.ht d.hs,inv,d.mark_fixed o,d.mark_ne o,
    exist,uniq⟩ V (d.label_count o ho) i j hne

variable {U} {o : (CoverPoint F τ s a b)} (H : Scheme U o d.invol (d.mark o))

/-- The projections and the corner phase follow from the concrete point
set. The elliptic argument only has to lift the torus projection. -/
def cover (ho : o.x ∈ (F.branchSet (endpoints a b))) (P : U.Phase τ) (hv : ∀ y : (CoverPoint F τ s a b), torClass τ (P.v y) = y.z)
    (N : SphereC ≃ SphereC) (x : U.Coordinate (d.mark o H.i) (d.mark o H.j))
    (coord : ∀ y : (CoverPoint F τ s a b), N y.x = fraction (x.X y) (x.Z y)) (norm : x.X o = -x.Z o)
    (cuts : ∀ e f, (∃ p, character T e f (U.value p) ≠ 0) → Nonempty (U.DiskCut e f)) :
    Pullback H F τ s where
  ρ := CoverPoint.x
  onto := CoverPoint.onto d.ht d.hs F a b
  phase := P
  corner := (mate_class_fixed_iff τ _).mp (by
    rw [hv]
    exact CoverPoint.at_corner d.ht d.hs d.corners o ho)
  over := fun y => by rw [y.eq,← hv y,torCell_class]
  N := N
  x := x
  coord := coord
  norm := norm
  cuts := cuts

/-- The actual finite test set, empty in genus one. -/
def indices : Finset (Finset ↥(Finset.erase (F.branchSet (endpoints a b)) o.x)) :=
  if F.branchGenus (endpoints a b) = 1 then ∅ else family H.B H.C H.c

theorem indices_bound :
    (d.indices H).card ≤ 1 + 6 * (F.branchGenus (endpoints a b) - 2) := by
  rw [indices]
  split
  · simp
  next hg =>
    obtain ⟨_,_,u,v,_⟩ := H.blocks hg
    exact family_card_le u v

theorem tests (u : Vec (F.branchGenus (endpoints a b))) :
    H.tests u ↔ ∀ S ∈ d.indices H,
      character T (H.V.labels H.A S).1 (H.V.labels H.A S).2 u = 0 := by
  by_cases hg : F.branchGenus (endpoints a b) = 1 <;> simp [Scheme.tests,indices,hg]

variable [CompactSpace (CoverPoint F τ s a b)] [ConnectedSpace (CoverPoint F τ s a b)]

/-- Concrete version of the inverse theorem. No hypothesis about the
graph of F or the size of its fibres occurs here. The genus in each Riemann theta
series is the number computed from the four polynomial fibres. -/
theorem inverse (ho : o.x ∈ F.branchSet (endpoints a b))
    (P : U.Phase τ) (hv : ∀ y : CoverPoint F τ s a b, torClass τ (P.v y) = y.z)
    (N : SphereC ≃ SphereC) (x : U.Coordinate (d.mark o H.i) (d.mark o H.j))
    (coord : ∀ y : CoverPoint F τ s a b, N y.x = fraction (x.X y) (x.Z y))
    (norm : x.X o = -x.Z o)
    (cuts : ∀ e f, (∃ p, character T e f (U.value p) ≠ 0) → Nonempty (U.DiskCut e f))
    (w : ℂ) (z : SphereC) :
    (∃ u : Vec (F.branchGenus (endpoints a b)),
      (∀ S ∈ d.indices H, character T (H.V.labels H.A S).1 (H.V.labels H.A S).2 u = 0) ∧
      InLattice τ (P.angle o u - w) ∧ N.symm (H.X u) = z) ↔ F.R z = cell τ s w := by
  let C := d.cover H ho P hv N x coord norm cuts
  rw [← C.inverse d.ht d.hs]
  apply exists_congr
  intro u
  rw [← d.tests H u]
  exact and_assoc.symm

end RectangleData
end PolygonLift.Theta
#print axioms PolygonLift.Theta.data_of_tolerance
#print axioms PolygonLift.Theta.RectangleData.scheme
#print axioms PolygonLift.Theta.RectangleData.cover
#print axioms PolygonLift.Theta.RectangleData.inverse
#print axioms PolygonLift.Theta.RectangleData.indices_bound
