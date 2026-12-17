module
public import ThetaTorus
public import BranchGenus

/-! The underlying set of the normalized pullback. Over an even corner
preimage the two local branches have the same pair of projections, so
one extra Boolean distinguishes them. This is a structure without any
default topology. In particular no subspace topology with a discrete
Boolean coordinate is imposed on the normalized curve. -/
@[expose] public section
open Complex Set
open scoped OnePoint Classical
noncomputable section
namespace PolygonLift.Theta
variable {F : RealFraction} {τ s a b : ℂ}

def endpoints (a b : ℂ) : Finset ℂ := {-a,a,-b,b}

structure CoverPoint (F : RealFraction) (τ s a b : ℂ) where
  x : SphereC
  z : EllipticTorus τ
  extra : Bool
  eq : F.R x = torCell τ s z
  allowed : extra = true → mate z = z ∧ x ∉ F.branchSet (endpoints a b)

namespace CoverPoint
variable (ht : 0 < τ.im) (hs : s ≠ 0) (hc : Corners τ s a b)

theorem ext {p q : CoverPoint F τ s a b}
    (hx : p.x = q.x) (hz : p.z = q.z) (he : p.extra = q.extra) : p = q := by
  cases p
  cases q
  congr

include ht hs in
theorem onto (F : RealFraction) (a b : ℂ) : Function.Surjective (@x F τ s a b) := by
  intro u
  obtain ⟨z,hz⟩ := torCell_surjective ht hs (F.R u)
  exact ⟨⟨u,z,false,hz.symm,by simp⟩,rfl⟩

include ht hs hc in
lemma at_corner (p : CoverPoint F τ s a b)
    (h : p.x ∈ F.branchSet (endpoints a b)) : mate p.z = p.z := by
  have he : p.x ∈ F.cornerFibre (endpoints a b) :=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1
  obtain ⟨t,ht',e⟩ := (F.mem_cornerFibre _ _).mp he
  exact (mate_fixed_iff_corner ht hs hc p.z).mpr ⟨t,by simpa [endpoints] using ht',
    p.eq.symm.trans e⟩

def swap (ht : 0 < τ.im) (hs : s ≠ 0) (p : CoverPoint F τ s a b) :
    CoverPoint F τ s a b where
  x := p.x
  z := mate p.z
  extra := if mate p.z = p.z ∧ p.x ∉ F.branchSet (endpoints a b) then !p.extra else false
  eq := p.eq.trans ((torCell_fibre ht hs _ _).mpr (Or.inr (by simp [mate])))
  allowed := by
    split
    · rename_i h
      intro _
      rw [h.1]
      exact h
    · simp

include ht hs in
theorem swap_twice : Function.Involutive (swap (F := F) (a := a) (b := b) ht hs) := by
  intro p
  refine ext rfl (by simp [swap,mate]) ?_
  have e : mate (mate p.z) = p.z := by simp [mate]
  simp only [swap,e,eq_comm (a := p.z)]
  split
  · simp
  · rename_i h
    cases t : p.extra
    · rfl
    · exact (h (p.allowed t)).elim

include ht hs hc in
theorem fixed_iff (p : CoverPoint F τ s a b) :
    swap ht hs p = p ↔ p.x ∈ F.branchSet (endpoints a b) := by
  constructor
  · intro h
    have hz : mate p.z = p.z := congrArg z h
    have he := congrArg extra h
    by_contra hn
    simp [swap,hz,hn] at he
  · intro h
    have no : p.extra ≠ true := fun e => (p.allowed e).2 h
    exact ext rfl (at_corner ht hs hc p h) (by simp [swap,h,no])

include ht hs in
theorem fibre (p q : CoverPoint F τ s a b) :
    p.x = q.x ↔ p = q ∨ p = swap ht hs q := by
  constructor
  · intro e
    have h := (torCell_fibre ht hs p.z q.z).mp
      (p.eq.symm.trans ((congrArg F.R e).trans q.eq))
    by_cases hq : mate q.z = q.z ∧ q.x ∉ F.branchSet (endpoints a b)
    · have eq : p.z = q.z := h.elim id fun k => k.trans hq.1
      by_cases eb : p.extra = q.extra
      · exact Or.inl (ext e eq eb)
      · refine Or.inr (ext e (eq.trans hq.1.symm) ?_)
        simp only [swap, ite_eq_left hq]
        revert eb
        cases p.extra <;> cases q.extra <;> simp
    · have sq : q.extra = false := Bool.eq_false_iff.mpr (fun k => hq (q.allowed k))
      have sp : p.extra = false := by
        apply Bool.eq_false_iff.mpr
        intro k
        obtain ⟨u,v⟩ := p.allowed k
        apply hq
        refine ⟨?_,e ▸ v⟩
        rcases h with h|h
        · rwa [h] at u
        · rw [h,show mate (mate q.z) = q.z by simp [mate]] at u
          exact u.symm
      exact h.imp (fun k => ext e k (sp.trans sq.symm))
        (fun k => ext e k (by simp [swap,hq,sp]))
  · rintro (rfl|rfl) <;> rfl

end CoverPoint
end PolygonLift.Theta
#print axioms PolygonLift.Theta.CoverPoint.fibre
#print axioms PolygonLift.Theta.CoverPoint.fixed_iff
