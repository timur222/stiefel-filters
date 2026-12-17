module
public import EllipticOnto
public import EllipticDet
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! The exact fibre of a degree-two theta map. Extend a separation
statement for nonfixed arguments of the involution to the four fixed
classes by openness. This avoids dividing by a double zero. -/
@[expose] public section
open Complex Topology Set Filter
noncomputable section
namespace PolygonLift.Theta

def InLattice (τ z : ℂ) : Prop := ∃ m n : ℤ, z = (m:ℂ) + τ*n

def Related (τ z w : ℂ) : Prop :=
  InLattice τ (z-w) ∨ InLattice τ (z+w-1/2)

lemma related_iff (τ z w : ℂ) : Related τ z w ↔
    ∃ m n : ℤ, z = w + m + τ*n ∨ z = 1/2-w + m + τ*n := by
  constructor
  · rintro (⟨m,n,e⟩|⟨m,n,e⟩)
    · exact ⟨m,n,Or.inl (by linear_combination e)⟩
    · exact ⟨m,n,Or.inr (by linear_combination e)⟩
  · rintro ⟨m,n,e|e⟩
    · exact Or.inl ⟨m,n,by linear_combination e⟩
    · exact Or.inr ⟨m,n,by linear_combination e⟩

lemma related_cell {τ z w : ℂ} (s : ℂ) (h : Related τ z w) :
    cell τ s z = cell τ s w := by
  obtain ⟨m,n,e|e⟩ := (related_iff _ _ _).mp h
  · rw [e,cell_shift]
  · rw [e,cell_shift,cell_reflect]

lemma lattice_closed {τ : ℂ} (ht : 0 < τ.im) : IsClosed {z | InLattice τ z} := by
  let b := fun z : ℂ => z.im/τ.im
  let a := fun z : ℂ => z.re - τ.re*b z
  have hb : Continuous b := by unfold b; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have h : {z | InLattice τ z} =
      (a ⁻¹' range ((↑) : ℤ → ℝ)) ∩ (b ⁻¹' range ((↑) : ℤ → ℝ)) := by
    ext z
    constructor
    · rintro ⟨m,n,rfl⟩
      have e : b ((m : ℂ) + τ*n) = n := by
        simp [b,mul_div_cancel_left₀ _ ht.ne']
      exact ⟨⟨m,by simp [a,e]⟩,⟨n,e.symm⟩⟩
    · rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
      refine ⟨m,n,Complex.ext ?_ ?_⟩
      · simp [hm,hn,a]
      · simp [hn,b,mul_div_cancel₀ _ ht.ne']
  rw [h]
  exact (Real.isClosed_range_intCast.preimage ha).inter (Real.isClosed_range_intCast.preimage hb)

lemma extend_related {τ : ℂ} (ht : 0 < τ.im) (R : ℂ → SphereC)
    (hc : Continuous R) (ho : IsOpenMap R)
    (sep : ∀ z w, ¬InLattice τ (w+w-1/2) → R z = R w → Related τ z w)
    (z w : ℂ) (he : R z = R w) : Related τ z w := by
  let fixed := {v : ℂ | InLattice τ (v+v-1/2)}
  have cf : fixed.Countable := by
    refine (Set.countable_range (fun p : ℤ × ℤ => ((p.1:ℂ)+τ*p.2+1/2)/2)).mono ?_
    rintro v ⟨m,n,h⟩
    exact ⟨(m,n),by dsimp; linear_combination -h / 2⟩
  have hrel : IsClosed {p : ℂ × ℂ | Related τ p.1 p.2} :=
    ((lattice_closed ht).preimage (continuous_fst.sub continuous_snd)).union
      ((lattice_closed ht).preimage ((continuous_fst.add continuous_snd).sub continuous_const))
  by_contra hn
  have hb := hrel.isOpen_compl.mem_nhds
    (show (z,w) ∈ {p : ℂ × ℂ | Related τ p.1 p.2}ᶜ from hn)
  rw [nhds_prod_eq] at hb
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_prod_iff.mp hb
  have hRU : R '' U ∈ 𝓝 (R w) := he ▸ ho.image_mem_nhds hu
  have hs : V ∩ R ⁻¹' (R '' U) ∈ 𝓝 w := inter_mem hv (hc.continuousAt hRU)
  obtain ⟨v,⟨hv',⟨u,hu',e⟩⟩,hnv⟩ := mem_closure_iff_nhds.mp ((cf.dense_compl ℂ) w) _ hs
  exact @hsub (u,v) ⟨hu',hv'⟩ (sep u v hnv e)

end PolygonLift.Theta
