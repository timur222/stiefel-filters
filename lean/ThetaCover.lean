module
public import ThetaSystem
public import ThetaPhase
public import NormalizedRectangle

/-! Reconstruction on the marked normalized pullback.

The geometric inputs specify the two projections of a curve over the
fibre product, its periods, a cut for each nonzero section and Abel data.
They do not require solving the finite equations or any theta formula
for the projection to the sphere. The result is equality of the whole
solution set, not just correctness at a prescribed Abel integral. -/
@[expose] public section
open Complex Matrix Set
open scoped OnePoint
noncomputable section
namespace PolygonLift.Theta
open RealFraction

variable {g : ℕ} {Y α : Type} [TopologicalSpace Y] [DecidableEq α] [DecidableEq Y]
    {T : Period g} {U : TorusMap Y T} {o : Y} {ι : Y → Y} {b : α ↪ Y}
    {H : Scheme U o ι b} {F : RealFraction} {τ s : ℂ}

/-- Coordinates of a normalized pullback. The same point y has an
ordinary sphere coordinate ρ(y) and an elliptic coordinate phase.v y.
The change N takes the three marked sphere values to 0,1,-1. -/
structure Pullback (H : Scheme U o ι b) (F : RealFraction) (τ s : ℂ) where
  ρ : Y → SphereC
  onto : Function.Surjective ρ
  phase : U.Phase τ
  corner : ∃ m n : ℤ, 2 * phase.v o = 1/2 + m + τ*n
  over : ∀ y, F.R (ρ y) = cell τ s (phase.v y)
  N : SphereC ≃ SphereC
  x : U.Coordinate (b H.i) (b H.j)
  coord : ∀ y, N (ρ y) = fraction (x.X y) (x.Z y)
  norm : x.X o = -x.Z o
  cuts : ∀ a d, (∃ p, character T a d (U.value p) ≠ 0) → Nonempty (U.DiskCut a d)

namespace Pullback
variable (C : Pullback H F τ s)

def X (u : Vec g) := C.N.symm (H.X u)
def L (u : Vec g) := cell τ s (C.phase.angle o u)

/-- One phase congruence in addition to the theta tests. -/
def system (w : ℂ) (u : Vec g) : Prop :=
  H.tests u ∧ InLattice τ (C.phase.angle o u - w)

theorem X_neg (u : Vec g) : C.X (-u) = C.X u :=
  congrArg C.N.symm (readPair_neg _ _ _ _)

variable [CompactSpace Y] [ConnectedSpace Y]

theorem maps (y : Y) (u : Vec g) (hu : U.abelMap y = cls T u) :
    C.X u = C.ρ y ∧ C.L u = F.R (C.ρ y) := by
  constructor
  · rw [X,H.evaluate C.x (U.degree_of_disk_cuts C.cuts) C.norm y hu,
      ← C.coord,C.N.symm_apply_apply]
  · obtain ⟨m,n,e⟩ := C.phase.linear o H.A.base y u hu
    rw [C.over,e,cell_shift]
    rfl

theorem graph (x t : SphereC) :
    (∃ u, H.tests u ∧ C.X u = x ∧ C.L u = t) ↔ F.R x = t := by
  constructor
  · rintro ⟨u,ht,rfl,rfl⟩
    obtain ⟨y,hy⟩ := (H.tests_iff u).mp ht
    obtain ⟨hx,hl⟩ := C.maps y u hy
    rw [hx,hl]
  · intro he
    obtain ⟨y,rfl⟩ := C.onto x
    obtain ⟨hx,hl⟩ := C.maps y (U.value y) rfl
    exact ⟨_,(H.tests_iff _).mpr ⟨y,rfl⟩,hx,hl.trans he⟩

/-- All solutions, including the four corner fibres and poles. The
elliptic involution is necessary to obtain the prescribed angle w. -/
theorem inverse (ht : 0 < τ.im) (hs : s ≠ 0) (w : ℂ) (x : SphereC) :
    (∃ u, C.system w u ∧ C.X u = x) ↔ F.R x = cell τ s w := by
  constructor
  · rintro ⟨u,⟨tests,h⟩,rfl⟩
    exact (C.graph _ _).mp ⟨u,tests,rfl,related_cell s (Or.inl h)⟩
  · intro he
    obtain ⟨u,tests,hx,hl⟩ := (C.graph _ _).mpr he
    obtain ⟨m,n,h|h⟩ := (cell_fibre ht hs _ _).mp hl
    · exact ⟨u,⟨tests,m,n,by linear_combination h⟩,hx⟩
    · obtain ⟨y,hy⟩ := (H.tests_iff u).mp tests
      have neg : H.tests (-u) := by
        apply (H.tests_iff _).mpr
        exact ⟨ι y,by rw [H.A.opposite,hy,map_neg]⟩
      obtain ⟨k,l,hh⟩ := C.phase.flip o C.corner u
      refine ⟨-u,⟨neg,k-m,l-n,?_⟩,(C.X_neg _).trans hx⟩
      push_cast
      linear_combination hh-h

end Pullback

/-- An angle on an individual tile always gives the value at its
actual point of the quotient. A prescribed sphere preimage selects
the corresponding branch of the finite system. -/
theorem theta_on_tiles [CompactSpace Y] [ConnectedSpace Y]
    {h : ℝ} (hh : 0 < h) (hs : s ≠ 0) (C : Pullback H F (I*h) s)
    {M : RectangleMap} {ε : ℂ} (J : F.JacobiPresentation M h s ε) :
    let G := M.toHalfTile.grid F
    let A := M.toHalfTile.columns F G
    F.Presents A.Xmap A.L ∧
    ∀ (k : Fin F.degree) (i : G.ι) (q : ModelSq),
      let y := Quotient.mk (Setoid.ker A.project) (k,i,q)
      let w := tileAngle M F h ε G k i q
      ∃ u, C.system w u ∧ C.X u = (A.Xmap y).val ∧ C.L u = A.L y := by
  obtain ⟨_,_,_,_,pr,values⟩ := J
  intro G A
  refine ⟨pr,?_⟩
  intro k i q y w
  have he : F.R (A.Xmap y).val = cell (I*h) s w :=
    (A.on_surface y).symm.trans (values k i q)
  obtain ⟨u,hu,hx⟩ := (C.inverse (by simpa using hh) hs w _).mpr he
  exact ⟨u,hu,hx,(related_cell s (Or.inl hu.2)).trans (values k i q).symm⟩

end PolygonLift.Theta
#print axioms PolygonLift.Theta.Pullback.graph
#print axioms PolygonLift.Theta.Pullback.inverse
#print axioms PolygonLift.Theta.theta_on_tiles
