module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Local normalization of a pullback above a branch value

First build actual analytic coordinates and their local analytic inverses.
The two projections of the normalized monomial curve are then explicit.
The degrees below are analytic orders in the parameter on each branch.
-/

@[expose] public section
open Complex Topology Set Filter
open scoped ENat
noncomputable section
namespace PolygonLift.LocalNormalization

variable {f : ℂ → ℂ} {a : ℂ} {e : ℕ}

/-- An analytic root of a unit, obtained by locally inverting the power map
at any one of the roots of its value. -/
theorem analytic_root (ha : AnalyticAt ℂ f a) (hn : f a ≠ 0) (he : 0 < e) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, r z ^ e = f z := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (f a) he
  have bn : b ≠ 0 := by
    rintro rfl
    exact hn (hb.symm.trans (zero_pow he.ne'))
  let p : ℂ → ℂ := fun z => z ^ e
  have hp : AnalyticAt ℂ p b := analyticAt_id.pow e
  have hd : deriv p b ≠ 0 := by
    change deriv (fun z : ℂ => z ^ e) b ≠ 0
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (pow_ne_zero _ bn)
  let r := hp.hasStrictDerivAt.localInverse p _ _ hd
  have hr : AnalyticAt ℂ r (p b) := hp.analyticAt_localInverse hd
  have hi : ∀ᶠ y in 𝓝 (p b), p (r y) = y := hp.hasStrictDerivAt.eventually_right_inverse hd
  have h0 : r (p b) = b := (hp.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  change p b = f a at hb
  rw [hb] at hr hi h0
  exact ⟨r ∘ f,hr.comp ha,by simpa only [Function.comp_apply,h0] using bn,ha.continuousAt.eventually hi⟩

/-- Coordinate normal form with a two-sided local analytic inverse. -/
theorem normal_form (ha : AnalyticAt ℂ f a) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e) :
    ∃ w v : ℂ → ℂ, AnalyticAt ℂ w a ∧ w a = 0 ∧ deriv w a ≠ 0 ∧
      AnalyticAt ℂ v 0 ∧ v 0 = a ∧ (∀ᶠ z in 𝓝 a, v (w z) = z) ∧
      (∀ᶠ t in 𝓝 0, w (v t) = t) ∧ ∀ᶠ z in 𝓝 a, f z - f a = w z ^ e := by
  have hu : AnalyticAt ℂ (fun z => f z - f a) a := ha.sub analyticAt_const
  obtain ⟨g,hg,hne,hfact⟩ := hu.analyticOrderAt_eq_natCast.mp ho
  obtain ⟨r,hr,hr0,heq⟩ := analytic_root hg hne he
  let w := fun z => (z - a) * r z
  have hw : AnalyticAt ℂ w a := (analyticAt_id.sub analyticAt_const).mul hr
  have hw0 : w a = 0 := by simp [w]
  have hd : deriv w a ≠ 0 := by
    have d := ((hasDerivAt_id' a).sub_const a).mul hr.differentiableAt.hasDerivAt
    change deriv ((fun z => z - a) * r) a ≠ 0
    rw [d.deriv]
    simpa using hr0
  let v := hw.hasStrictDerivAt.localInverse w _ _ hd
  have hv : AnalyticAt ℂ v (w a) := hw.analyticAt_localInverse hd
  have hl : ∀ᶠ z in 𝓝 a, v (w z) = z := hw.hasStrictDerivAt.eventually_left_inverse hd
  have hi : ∀ᶠ t in 𝓝 (w a), w (v t) = t := hw.hasStrictDerivAt.eventually_right_inverse hd
  have hv0 := hl.self_of_nhds
  rw [hw0] at hv hi hv0
  refine ⟨w,v,hw,hw0,hd,hv,hv0,hl,hi,?_⟩
  filter_upwards [hfact,heq] with z hz h
  simp only [w,mul_pow,h,hz,smul_eq_mul]

/-- A single product neighborhood for the two local normal coordinates. -/
theorem pullback_orders {k : ℕ} {g : ℂ → ℂ} {b : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e)
    (hk : 0 < k) (ht : analyticOrderAt (fun z => g z - g b) b = k) (hab : f a = g b) :
    ∃ z s : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a = 0 ∧ deriv z a ≠ 0 ∧
      AnalyticAt ℂ s b ∧ s b = 0 ∧ deriv s b ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,b), f p.1 = g p.2 ↔ s p.2 ^ k = z p.1 ^ e := by
  obtain ⟨z,_,za,z0,zd,_,_,_,_,fz⟩ := normal_form hf he ho
  obtain ⟨s,_,sa,s0,sd,_,_,_,_,gs⟩ :=
    normal_form hg hk ht
  refine ⟨z,s,za,z0,zd,sa,s0,sd,?_⟩
  filter_upwards [(continuous_fst.tendsto (a,b)).eventually fz,
    (continuous_snd.tendsto (a,b)).eventually gs] with p hp hq
  rw [← hq,← hp,hab,sub_left_inj,eq_comm]

/-- Both sides of the fibre product in their normal coordinates. -/
theorem pullback {g : ℂ → ℂ} {b : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e)
    (ht : analyticOrderAt (fun z => g z - g b) b = 2) (hab : f a = g b) :
    ∃ z s : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a = 0 ∧ deriv z a ≠ 0 ∧
      AnalyticAt ℂ s b ∧ s b = 0 ∧ deriv s b ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,b), f p.1 = g p.2 ↔ s p.2 ^ 2 = z p.1 ^ e :=
  pullback_orders hf hg he ho (k := 2) (by decide) (by simpa using ht) hab

def model (e : ℕ) := {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ e}

/-- One branch for e odd, including the point above zero. -/
def oddParam (e : ℕ) (t : ℂ) : ℂ × ℂ := (t ^ 2,t ^ e)

theorem odd_bijective (he : Odd e) : BijOn (oddParam e) univ (model e) := by
  refine ⟨?_,?_,?_⟩
  · intro t _
    change (t ^ e) ^ 2 = (t ^ 2) ^ e
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  · intro t _ u _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with rfl|rfl
    · rfl
    rw [he.neg_pow,CharZero.neg_eq_self_iff] at h₂
    have hu : u = 0 := by
      by_contra hn
      exact pow_ne_zero e hn h₂
    simp [hu]
  · rintro ⟨z,s⟩ h
    change s ^ 2 = z ^ e at h
    obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    rw [← pow_mul,Nat.mul_comm,pow_mul] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl
    · exact ⟨t,mem_univ _,rfl⟩
    · exact ⟨-t,mem_univ _,by simp [oddParam,he.neg_pow]⟩

theorem odd_fibre (t u : ℂ) :
    (oddParam e t).1 = (oddParam e u).1 ↔ t = u ∨ t = -u :=
  sq_eq_sq_iff_eq_or_eq_neg

theorem odd_zero (t : ℂ) : (oddParam e t).1 = 0 ↔ t = 0 := by simp [oddParam]

/-- Two distinct parameters for the first projection over z ≠ 0. -/
theorem odd_two {z : ℂ} (hz : z ≠ 0) :
    ∃ t : ℂ, t ≠ -t ∧ ∀ u, (oddParam e u).1 = z ↔ u = t ∨ u = -t := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  refine ⟨t,?_,fun u => odd_fibre u t⟩
  intro h
  exact hz (by simp [CharZero.neg_eq_self_iff.mp h.symm])

private theorem order_power (n : ℕ) : analyticOrderAt (fun z : ℂ => z ^ n) 0 = n := by
  change analyticOrderAt ((id : ℂ → ℂ) ^ n) 0 = n
  rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_one]

theorem odd_orders (e : ℕ) :
    analyticOrderAt (fun t => (oddParam e t).1) 0 = 2 ∧
    analyticOrderAt (fun t => (oddParam e t).2) 0 = e :=
  ⟨by simpa only [Nat.cast_ofNat,oddParam] using order_power 2,order_power e⟩

/-- For e=2k the sign is a separate label even above zero. -/
def evenParam (k : ℕ) (i : Bool) (t : ℂ) : ℂ × ℂ :=
  (t, if i then t ^ k else -(t ^ k))

theorem even_image (k : ℕ) (z s : ℂ) :
    (z,s) ∈ model (2*k) ↔ ∃ i : Bool, evenParam k i z = (z,s) := by
  change s ^ 2 = z ^ (2*k) ↔ _
  rw [Nat.mul_comm,pow_mul,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  · rintro ⟨i,h⟩
    cases i
    · exact Or.inr (congrArg Prod.snd h).symm
    · exact Or.inl (congrArg Prod.snd h).symm

theorem even_injective (k : ℕ) (i : Bool) : Function.Injective (evenParam k i) :=
  fun _ _ h => congrArg Prod.fst h

theorem even_fibre (k : ℕ) (z : ℂ) (i : Bool) (t : ℂ) :
    (evenParam k i t).1 = z ↔ t = z := Iff.rfl

theorem even_zero {k : ℕ} (hk : 0 < k) (i : Bool) : evenParam k i 0 = (0,0) := by
  simp [evenParam,zero_pow hk.ne']

theorem even_separated (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fun i => evenParam k i z) := by
  intro i j h
  have hn := pow_ne_zero k hz
  have he := congrArg Prod.snd h
  cases i <;> cases j
  · rfl
  · exact False.elim (hn (CharZero.neg_eq_self_iff.mp he))
  · exact False.elim (hn (CharZero.neg_eq_self_iff.mp he.symm))
  · rfl

theorem even_orders (k : ℕ) (i : Bool) :
    analyticOrderAt (fun t => (evenParam k i t).1) 0 = 1 ∧
    analyticOrderAt (fun t => (evenParam k i t).2) 0 = k := by
  refine ⟨analyticOrderAt_id,?_⟩
  cases i
  · change analyticOrderAt (-(fun t : ℂ => t ^ k)) 0 = k
    rw [analyticOrderAt_neg,order_power]
  · exact order_power k

end PolygonLift.LocalNormalization
#print axioms PolygonLift.LocalNormalization.normal_form
#print axioms PolygonLift.LocalNormalization.pullback
#print axioms PolygonLift.LocalNormalization.odd_bijective
#print axioms PolygonLift.LocalNormalization.even_image
#print axioms PolygonLift.LocalNormalization.odd_orders
#print axioms PolygonLift.LocalNormalization.even_orders
