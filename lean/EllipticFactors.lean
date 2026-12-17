module
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section
open Complex Topology Filter
open scoped Real
noncomputable section
namespace PolygonLift.Theta

namespace Factors

/-! A direct proof of the Jacobi product up to an everywhere nonzero
constant. A finite set indexes a term of the product expansion. Its
charge is the excess of occupied nonnegative over negative integers. -/

def orient (k : ℤ) := if 0 ≤ k then (1:ℤ) else -1
def charge (S : Finset ℤ) := ∑ k ∈ S, orient k
def energy (S : Finset ℤ) := ∑ k ∈ S, orient k * (2*k+1)
private def toggle (S : Finset ℤ) := if 0 ∈ S then S.erase 0 else insert 0 S

private lemma toggle_twice (S : Finset ℤ) : toggle (toggle S) = S := by
  by_cases h : 0 ∈ S <;> simp [toggle,h]

private def toggleE : Equiv.Perm (Finset ℤ) :=
  ⟨toggle,toggle,toggle_twice,toggle_twice⟩

private def shiftE : Equiv.Perm (Finset ℤ) where
  toFun S := S.map (Equiv.addRight 1).toEmbedding
  invFun S := S.map (Equiv.addRight (1:ℤ)).symm.toEmbedding
  left_inv S := by ext k; simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv S := by ext k; simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

private def step := shiftE.trans toggleE

private lemma sum_toggle (f : ℤ → ℤ) (S : Finset ℤ) :
    ∑ k ∈ toggle S, f k =
      f 0 + ∑ k ∈ S, if k = 0 then -f k else f k := by
  by_cases h : 0 ∈ S
  · rw [toggle, ite_eq_left h, ← Finset.sum_erase_add _ _ h]
    have e : ∑ k ∈ S.erase 0, (if k = 0 then -f k else f k) =
        ∑ k ∈ S.erase 0, f k :=
      Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
    rw [e,ite_eq_left rfl]
    ring
  · rw [toggle,ite_eq_right h,Finset.sum_insert h]
    congr 1
    exact Finset.sum_congr rfl fun k hk =>
      (ite_eq_right (show k ≠ 0 from fun e => h (e ▸ hk))).symm

private lemma charge_step (S : Finset ℤ) : charge (step S) = charge S + 1 := by
  change ∑ k ∈ toggle (S.map (Equiv.addRight 1).toEmbedding), orient k = _
  rw [sum_toggle, Finset.sum_map, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, orient]
  split_ifs <;> omega

private lemma energy_step (S : Finset ℤ) : energy (step S) = energy S + 2 * charge S + 1 := by
  change ∑ k ∈ toggle (S.map (Equiv.addRight 1).toEmbedding), orient k * (2*k+1) = _
  rw [sum_toggle, Finset.sum_map, add_comm, energy,charge,Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, orient]
  by_cases hk : 0 ≤ k
  · simp [hk, show 0 ≤ k+1 by omega, show k+1 ≠ 0 by omega]
    ring
  by_cases hm : k+1 = 0
  · simp [hm,hk]; omega
  · simp [hk,hm,show ¬ 0 ≤ k+1 by omega]
    ring

def factor (z τ : ℂ) (k : ℤ) :=
  exp (Real.pi*I*((orient k:ℂ)*((2*k+1)*τ + 2*z)))

def weight (z τ : ℂ) (S : Finset ℤ) :=
  exp (Real.pi * I * ((energy S:ℂ)*τ + 2*(charge S:ℂ)*z))

lemma weight_eq (z τ : ℂ) (S : Finset ℤ) :
    weight z τ S = ∏ k ∈ S, factor z τ k := by
  unfold weight factor energy charge
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma weight_step (z τ : ℂ) (S : Finset ℤ) :
    weight z τ (step S) = factor z τ 0 * exp (2*Real.pi*I*charge S*τ) * weight z τ S := by
  simp only [weight,factor,energy_step,charge_step,←exp_add]
  have h : orient 0 = 1 := rfl
  rw [h]
  push_cast
  congr 1
  ring


lemma summable_factor (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    Summable fun k => ‖factor z τ k‖ := by
  let q := exp (2*Real.pi*I*τ)
  have hq : ‖q‖ < 1 := by
    rw [show q = exp ((2*Real.pi:ℂ)*τ*I) by dsimp [q]; congr 1; ring, norm_exp,
      Real.exp_lt_one_iff,mul_I_re]
    simpa using mul_pos (show (0:ℝ) < 2*Real.pi by positivity) ht
  have sm := summable_geometric_of_norm_lt_one hq
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (sm.mul_left (factor z τ 0)).norm.congr
    intro n
    congr 1
    have h : orient n = 1 := by simp [orient]
    dsimp [q]
    rw [← exp_nat_mul]
    unfold factor
    rw [←exp_add,h,show orient 0 = 1 from rfl]
    push_cast
    congr 1
    ring
  · rw [← summable_nat_add_iff 1]
    apply (sm.mul_left (factor z τ (-1))).norm.congr
    intro n
    congr 1
    have h : orient (-((n:ℤ)+1)) = -1 := by unfold orient; rw [ite_eq_right (by omega)]
    dsimp [q]
    rw [←exp_nat_mul]
    unfold factor
    rw [←exp_add,h,show orient (-1) = -1 from rfl]
    push_cast
    congr 1
    ring

private def partialSum (z τ : ℂ) (n : ℤ) := ∑' S : {S // charge S = n}, weight z τ S

private lemma partialSum_step (z τ : ℂ) (n : ℤ) :
    partialSum z τ (n+1) = factor z τ 0 * exp (2*Real.pi*I*n*τ) * partialSum z τ n := by
  let e : {S // charge S = n} ≃ {S // charge S = n+1} :=
    step.subtypeEquiv (fun S => by rw [charge_step,add_left_inj])
  unfold partialSum
  rw [←e.tsum_eq,←tsum_mul_left]
  refine tsum_congr fun S => ?_
  change weight z τ (step S.val) = _
  rw [weight_step,S.property]

def normalizer (τ : ℂ) :=
  ∑' S : {S // charge S = 0}, exp (Real.pi*I*((energy S.val:ℂ)*τ))

private lemma partialSum_eq (z τ : ℂ) (n : ℤ) :
    partialSum z τ n = normalizer τ * jacobiTheta₂_term n z τ := by
  have term_step (m : ℤ) : jacobiTheta₂_term (m+1) z τ =
      factor z τ 0 * exp (2*Real.pi*I*m*τ) * jacobiTheta₂_term m z τ := by
    unfold jacobiTheta₂_term factor
    rw [←exp_add,←exp_add,show orient 0 = 1 from rfl]
    push_cast
    congr 1
    ring
  induction n using Int.induction_on with
  | zero =>
    simp only [jacobiTheta₂_term, Int.cast_zero,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      zero_add,exp_zero,mul_one]
    exact tsum_congr fun S => by rw [weight,S.property]; simp
  | succ n ih =>
    rw [partialSum_step,term_step,ih]
    ring
  | pred n ih =>
    apply mul_left_cancel₀ (mul_ne_zero (show factor z τ 0 ≠ 0 from exp_ne_zero _)
      (exp_ne_zero (2*Real.pi*I*(-(n:ℂ)-1)*τ)))
    have e := partialSum_step z τ (-(n:ℤ)-1)
    have t := term_step (-(n:ℤ)-1)
    rw [sub_add_cancel,ih,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one] at e
    rw [sub_add_cancel,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one] at t
    rw [← e,t]
    ring

theorem product_eq (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    (∏' k, (1 + factor z τ k)) = normalizer τ * jacobiTheta₂ z τ := by
  have h := summable_finsetProd_of_summable_norm (summable_factor z ht)
  rw [tprod_one_add h,←(h.hasSum.tsum_fiberwise charge).tsum_eq,jacobiTheta₂,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← partialSum_eq]
  exact tsum_congr fun S => (weight_eq z τ S.val).symm


lemma factor_zero (z τ : ℂ) (k : ℤ) :
    1 + factor z τ k = 0 ↔ ∃ m : ℤ, z = 1/2 + m - τ*((k:ℂ)+1/2) := by
  let u := (Real.pi : ℂ)*I*((2*k+1)*τ + 2*z)
  have he : 1 + factor z τ k = 0 ↔ exp u = -1 := by
    unfold factor orient
    split
    · simp [u,add_eq_zero_iff_neg_eq]
      exact eq_comm
    · simp only [Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,exp_neg]
      change 1 + (exp u)⁻¹ = 0 ↔ _
      rw [add_comm, add_eq_zero_iff_eq_neg, inv_eq_iff_eq_inv, inv_neg,inv_one]
  rw [he,←exp_pi_mul_I,exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro m
  have hn : (Real.pi:ℂ) * I * 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero) (by norm_num)
  conv_rhs => rw [←mul_right_inj' hn]
  unfold u
  constructor <;> intro h <;> linear_combination h

def omitOne (z τ : ℂ) (k j : ℤ) := if j = k then 0 else factor z τ j

theorem omitOne_summable (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) (k : ℤ) :
    Summable fun j => ‖omitOne z τ k j‖ :=
  (summable_factor z ht).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => by unfold omitOne; split <;> simp)

theorem product_split (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) (k : ℤ) :
    (∏' j, (1 + factor z τ j)) =
      (1 + factor z τ k) * ∏' j, (1 + omitOne z τ k j) := by
  have hm := multipliable_one_add_of_summable (omitOne_summable z ht k)
  have he : Function.update (fun j => 1 + factor z τ j) k 1 =
      (fun j => 1 + omitOne z τ k j) := by
    ext j
    by_cases h : j = k <;> simp [h,omitOne,Function.update]
  rw [Multipliable.tprod_eq_mul_tprod_ite' k (by rwa [he])]
  congr 1
  apply tprod_congr
  intro j
  by_cases h : j = k <;> simp [h,omitOne]

theorem normalizer_ne {τ : ℂ} (ht : 0 < τ.im) : normalizer τ ≠ 0 := by
  have h : (∏' k, (1 + factor 0 τ k)) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable _ (summable_factor 0 ht)
    intro k h
    obtain ⟨m,e⟩ := (factor_zero 0 τ k).mp h
    have eq := congrArg Complex.im e
    simp [ht.ne'] at eq
    have he : (k:ℝ) + 1/2 ≠ 0 := by
      intro hx
      have hh : (2:ℝ) * (k:ℝ) + 1 = 0 := by linarith
      have : (2:ℤ)*k+1=0 := by exact_mod_cast hh
      omega
    exact he (by simpa using eq)
  rw [product_eq _ ht] at h
  exact left_ne_zero_of_mul h

theorem jacobi_zero (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) :
    jacobiTheta₂ z τ = 0 ↔ ∃ k m : ℤ, z = 1/2 + m - τ*((k:ℂ)+1/2) := by
  rw [← mul_eq_zero_iff_left (normalizer_ne ht),←product_eq _ ht]
  constructor
  · intro h
    by_contra! hne
    exact tprod_one_add_ne_zero_of_summable (fun k hz => by
      obtain ⟨m,hm⟩ := (factor_zero z τ k).mp hz
      exact hne k m hm) (summable_factor z ht) h
  · rintro ⟨k,m,h⟩
    rw [product_split z ht k, (factor_zero z τ k).mpr ⟨m,h⟩, zero_mul]


private lemma uniform_bound (z τ w : ℂ) (hw : w ∈ Metric.ball z 1) (k j : ℤ) :
    ‖omitOne w τ k j‖ ≤ Real.exp (2*Real.pi) * ‖factor z τ j‖ := by
  unfold omitOne
  split
  · rw [norm_zero]
    positivity
  have he : |w.im - z.im| < 1 := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    exact (abs_im_le_norm (w-z)).trans_lt hw
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  rw [factor,factor,norm_exp,norm_exp,←Real.exp_add,Real.exp_le_exp]
  unfold orient
  split
  · simp [mul_re,mul_im]
    nlinarith [Real.pi_pos]
  · simp [mul_re,mul_im]
    nlinarith [Real.pi_pos]

lemma omitOne_continuous (z : ℂ) {τ : ℂ} (ht : 0 < τ.im) (k : ℤ) :
    ContinuousAt (fun w => ∏' j, (1 + omitOne w τ k j)) z := by
  let f := fun (S : Finset ℤ) (w : ℂ) => ∏ j ∈ S, omitOne w τ k j
  let u := fun j => Real.exp (2*Real.pi) * ‖factor z τ j‖
  have hu : Summable u := (summable_factor z ht).mul_left _
  have hf : ∀ S, ContinuousOn (f S) (Metric.ball z 1) := by
    intro S
    apply Continuous.continuousOn
    unfold f
    apply continuous_finsetProd
    intro j _
    unfold omitOne
    split
    · exact continuous_const
    · unfold factor
      fun_prop
  have hc := continuousOn_tsum hf
    (summable_finsetProd_of_summable_nonneg (f := u) (fun _ => by unfold u; positivity) hu)
    (fun S w hw => by
      unfold f
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => uniform_bound z τ w hw k j))
  apply (hc.continuousAt (Metric.ball_mem_nhds z one_pos)).congr
  exact Eventually.of_forall fun w =>
    (tprod_one_add (summable_finsetProd_of_summable_norm (omitOne_summable w ht k))).symm

lemma omitOne_ne {z τ : ℂ} (ht : 0 < τ.im) {k : ℤ} (hz : 1 + factor z τ k = 0) :
    (∏' j, (1 + omitOne z τ k j)) ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable _ (omitOne_summable z ht k)
  intro j
  unfold omitOne
  split
  · simp
  next h =>
    intro he
    obtain ⟨l,e⟩ := (factor_zero z τ j).mp he
    obtain ⟨m,e'⟩ := (factor_zero z τ k).mp hz
    have eq := congrArg Complex.im (e.symm.trans e')
    simp [ht.ne'] at eq
    exact h eq

theorem jacobi_simple {z τ : ℂ} (ht : 0 < τ.im) (hz : jacobiTheta₂ z τ = 0) :
    deriv (fun w : ℂ => jacobiTheta₂ w τ) z ≠ 0 := by
  obtain ⟨k,m,hm⟩ := (jacobi_zero z ht).mp hz
  let f := fun w => 1 + factor w τ k
  let g := fun w => ∏' j, (1 + omitOne w τ k j)
  let d := factor z τ k * (Real.pi * I * ((orient k:ℂ)*2))
  have hf : HasDerivAt f d z := by
    have h : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * I * ((orient k:ℂ) *
        ((2*k+1)*τ + 2*w))) (Real.pi * I * ((orient k:ℂ)*2)) z := by
      exact (((((hasDerivAt_id' z).const_mul 2).const_add ((2*k+1)*τ)).const_mul
        (orient k:ℂ)).const_mul (Real.pi*I)) |>.congr_deriv (by ring)
    exact h.cexp.const_add 1
  have hd : d ≠ 0 := by
    have ho : (orient k:ℂ) ≠ 0 := by unfold orient; split <;> norm_num
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero
      (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      (mul_ne_zero ho (by norm_num)))
  have he : f z = 0 := (factor_zero z τ k).mpr ⟨m,hm⟩
  have hg : ContinuousAt g z := omitOne_continuous z ht k
  have hn : g z ≠ 0 := omitOne_ne ht he
  have hfg : HasDerivAt (fun w => f w * g w) (d * g z) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    apply (((hasDerivAt_iff_tendsto_slope.mp hf).mul
      (hg.tendsto.mono_left nhdsWithin_le_nhds))).congr'
    exact Eventually.of_forall fun w => by simp [slope_def_field,he,div_mul_eq_mul_div]
  have hmain := (differentiableAt_jacobiTheta₂_fst z ht).hasDerivAt.const_mul
    (normalizer τ)
  have heq : (fun w => f w * g w) =
      fun w => normalizer τ * jacobiTheta₂ w τ := by
    funext w
    rw [← product_eq _ ht,product_split _ ht k]
  rw [heq] at hfg
  intro h
  have hdd := hfg.unique hmain
  rw [h,mul_zero] at hdd
  exact mul_ne_zero hd hn hdd

end Factors
end PolygonLift.Theta
#print axioms PolygonLift.Theta.Factors.product_eq
#print axioms PolygonLift.Theta.Factors.jacobi_zero
#print axioms PolygonLift.Theta.Factors.jacobi_simple
