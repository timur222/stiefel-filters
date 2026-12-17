module
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A strict perturbation for rational uniform approximation

No alternation hypothesis is needed. The sign of a first variation at
every active pair (band, point) suffices for a simultaneous improvement.
The denominator may have different signs on different bands.
-/

@[expose] public section
open Set Filter Topology Polynomial
noncomputable section
namespace PolygonLift.BandPerturbation

variable {P Q A B : ℝ[X]} {n m : ℕ} {μ : ℝ}

/-- No admissible degree n fraction has error strictly below μ everywhere. -/
def Optimal (l r c : Fin m → ℝ) (n : ℕ) (μ : ℝ) : Prop :=
  ∀ U V : ℝ[X], U.natDegree ≤ n → V.natDegree ≤ n →
    (∀ i, ∀ x ∈ Icc (l i) (r i), V.eval x ≠ 0) →
      ∃ i, ∃ x ∈ Icc (l i) (r i), μ ≤ |U.eval x / V.eval x - c i|

private theorem improvement {p q a b c t : ℝ}
    (ht : 0 < t) (hq : q ≠ 0) (hn : q + t*b ≠ 0)
    (hd : let d := (a*q-b*p)/(q*(q+t*b))
          d * (2*(p/q-c)+t*d) < 0) :
    |(p+t*a)/(q+t*b)-c| < |p/q-c| := by
  let d := (a*q-b*p)/(q*(q+t*b))
  have eq : (p+t*a)/(q+t*b)-c = p/q-c+t*d := by
    unfold d
    field_simp
    ring
  change d * (2*(p/q-c)+t*d) < 0 at hd
  rw [eq,← sq_lt_sq]
  linarith only [mul_neg_of_pos_of_neg ht hd]

/-- For one compact band the same positive step works at every point.
At an active point use the sign of the increment of the squared error.
At a strict point use continuity of the perturbed error itself. -/
private theorem band {K : Set ℝ} (hk : IsCompact K) (c : ℝ)
    (bound : ∀ x ∈ K, Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c| ≤ μ)
    (active : ∀ x ∈ K, |P.eval x / Q.eval x - c| = μ →
      (P.eval x / Q.eval x - c) * (A * Q - B * P).eval x < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ K, Q.eval y + t * B.eval y ≠ 0 ∧
      |(P.eval y + t * A.eval y) / (Q.eval y + t * B.eval y) - c| < μ := by
  let W := fun (t y : ℝ) => Q.eval y + t * B.eval y ≠ 0 ∧
    |(P.eval y + t * A.eval y) / (Q.eval y + t * B.eval y) - c| < μ
  suffices unif : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K, y ∈ K → 0 < t → W t y by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds unif,
      self_mem_nhdsWithin] with t ht ht0
    exact fun y hy => ht y hy hy ht0
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  let q := fun z : ℝ × ℝ => Q.eval z.2 + z.1 * B.eval z.2
  let p := fun z : ℝ × ℝ => P.eval z.2 + z.1 * A.eval z.2
  let u := fun z : ℝ × ℝ => P.eval z.2 / Q.eval z.2 - c
  let d := fun z : ℝ × ℝ => (A * Q - B * P).eval z.2 / (Q.eval z.2 * q z)
  have cq : Continuous q := (Q.continuous.comp continuous_snd).add
    (continuous_fst.mul (B.continuous.comp continuous_snd))
  have cp : Continuous p := (P.continuous.comp continuous_snd).add
    (continuous_fst.mul (A.continuous.comp continuous_snd))
  obtain ⟨hn,hb⟩ := bound x hx
  have hn' : q (0,x) ≠ 0 := by simpa [q] using hn
  rcases hb.lt_or_eq with hs|he
  · have hc : ContinuousAt (fun z => |p z / q z - c|) (0,x) :=
      ((cp.continuousAt.div cq.continuousAt hn').sub continuousAt_const).abs
    have le : |p (0,x) / q (0,x) - c| < μ := by simpa [p,q] using hs
    filter_upwards [cq.continuousAt.eventually_ne hn',hc.eventually (gt_mem_nhds le)]
      with z hz h _ _
    exact ⟨hz,h⟩
  · have cu : ContinuousAt u (0,x) :=
      (((P.continuous.comp continuous_snd).continuousAt).div
        ((Q.continuous.comp continuous_snd).continuousAt)
        (show (fun z : ℝ × ℝ => Q.eval z.2) (0,x) ≠ 0 from hn)).sub continuousAt_const
    have cd : ContinuousAt d (0,x) :=
      ((A * Q - B * P).continuous.comp continuous_snd).continuousAt.div
        (((Q.continuous.comp continuous_snd).continuousAt).mul cq.continuousAt)
        (mul_ne_zero hn hn')
    have ch : ContinuousAt (fun z => d z * (2*u z + z.1*d z)) (0,x) :=
      cd.mul ((continuousAt_const.mul cu).add (continuousAt_fst.mul cd))
    have hneg : d (0,x) * (2*u (0,x) + 0*d (0,x)) < 0 := by
      have ha := active x hx he
      simp only [u,d,q,zero_mul,add_zero,div_mul_eq_mul_div]
      apply div_neg_of_neg_of_pos _ (mul_self_pos.mpr hn)
      linarith only [ha]
    filter_upwards [cq.continuousAt.eventually_ne hn',ch.eventually (gt_mem_nhds hneg)]
      with z hz h hy ht
    refine ⟨hz,lt_of_lt_of_le (improvement ht (bound z.2 hy).1 hz ?_) (bound z.2 hy).2⟩
    change d z * (2*u z + z.1*d z) < 0 at h
    simpa only [d,u,q,eval_sub,eval_mul] using h

/-- Simultaneous strict improvement for every sufficiently small positive t. -/
theorem first_variation (l r c : Fin m → ℝ)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (active : ∀ i, ∀ x ∈ Icc (l i) (r i), |P.eval x / Q.eval x - c i| = μ →
      (P.eval x / Q.eval x - c i) * (A * Q - B * P).eval x < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ Icc (l i) (r i),
      (Q + C t * B).eval x ≠ 0 ∧ |(P + C t * A).eval x / (Q + C t * B).eval x - c i| < μ := by
  apply eventually_all.mpr
  intro i
  simpa only [eval_add,eval_mul,eval_C] using band isCompact_Icc (c i) (hb i) (active i)


/-- Compactness turns a strict pointwise estimate into a common smaller
error. The extra zero covers empty bands as well. -/
theorem uniform_bound (l r c : Fin m → ℝ) (hμ : 0 < μ)
    (h : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| < μ) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ν < μ ∧ ∀ i, ∀ x ∈ Icc (l i) (r i),
      |P.eval x / Q.eval x - c i| ≤ ν := by
  let f := fun (i : Fin m) (x : ℝ) => |P.eval x / Q.eval x - c i|
  let R := ⋃ i, f i '' Icc (l i) (r i)
  have hc : IsCompact R := by
    apply isCompact_iUnion
    intro i
    apply isCompact_Icc.image_of_continuousOn
    exact ((P.continuousOn.div Q.continuousOn (fun x hx => (h i x hx).1)).sub
      continuousOn_const).abs
  obtain ⟨ν,hν,mx⟩ := (hc.insert 0).exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  refine ⟨ν,mx (mem_insert _ _),?_,?_⟩
  · rcases mem_insert_iff.mp hν with rfl|hs
    · exact hμ
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hs
    exact (h i x hx).2
  · intro i x hx
    apply mx
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)

/-- One common step and one common strictly smaller bound for all bands. -/
theorem uniform_variation (l r c : Fin m → ℝ) (hμ : 0 < μ)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (active : ∀ i, ∀ x ∈ Icc (l i) (r i), |P.eval x / Q.eval x - c i| = μ →
      (P.eval x / Q.eval x - c i) * (A * Q - B * P).eval x < 0) :
    ∃ t ν : ℝ, 0 < t ∧ 0 ≤ ν ∧ ν < μ ∧ ∀ i, ∀ x ∈ Icc (l i) (r i),
      (Q + C t * B).eval x ≠ 0 ∧ |(P + C t * A).eval x / (Q + C t * B).eval x - c i| ≤ ν := by
  obtain ⟨t,ht,ht'⟩ := ((first_variation l r c hb active).and self_mem_nhdsWithin).exists
  obtain ⟨ν,hn,hs,hu⟩ := uniform_bound l r c hμ ht
  exact ⟨t,ν,ht',hn,hs,fun i x hx => ⟨(ht i x hx).1,hu i x hx⟩⟩

/-- A direction interpolating the negative residual at every active point
satisfies the strict sign condition. -/
theorem interpolated_variation (l r c : Fin m → ℝ) (hμ : 0 < μ)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (active : ∀ i, ∀ x ∈ Icc (l i) (r i), |P.eval x / Q.eval x - c i| = μ →
      (A * Q - B * P).eval x = c i - P.eval x / Q.eval x) :
    ∃ t ν : ℝ, 0 < t ∧ 0 ≤ ν ∧ ν < μ ∧ ∀ i, ∀ x ∈ Icc (l i) (r i),
      (Q + C t * B).eval x ≠ 0 ∧ |(P + C t * A).eval x / (Q + C t * B).eval x - c i| ≤ ν := by
  apply uniform_variation l r c hμ hb
  intro i x hx he
  have hn := abs_pos.mp (he.symm ▸ hμ : 0 < |P.eval x / Q.eval x - c i|)
  rw [active i x hx he, show c i - P.eval x / Q.eval x = -(P.eval x / Q.eval x - c i) by ring,
    mul_neg]
  exact neg_neg_of_pos (mul_self_pos.mpr hn)

/-- The necessary condition for optimality holds for *every* direction
of the permitted numerator and denominator degrees. -/
theorem contact (l r c : Fin m → ℝ) (hμ : 0 < μ)
    (hn : max P.natDegree Q.natDegree ≤ n)
    (hb : ∀ i, ∀ x ∈ Icc (l i) (r i), Q.eval x ≠ 0 ∧ |P.eval x / Q.eval x - c i| ≤ μ)
    (opt : Optimal l r c n μ) (A B : ℝ[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ n) :
    ∃ i : Fin m, ∃ x ∈ Icc (l i) (r i), |P.eval x / Q.eval x - c i| = μ ∧
      0 ≤ (P.eval x / Q.eval x - c i) * (A * Q - B * P).eval x := by
  by_contra! h
  obtain ⟨t,ν,_,_,hs,ht⟩ := uniform_variation (A := A) (B := B) l r c hμ hb h
  obtain ⟨hp,hq⟩ := max_le_iff.mp hn
  have ha := natDegree_add_le_of_degree_le hp ((natDegree_C_mul_le t A).trans hA)
  have hc := natDegree_add_le_of_degree_le hq ((natDegree_C_mul_le t B).trans hB)
  obtain ⟨i,x,hx,he⟩ := opt _ _ ha hc (fun i x hx => (ht i x hx).1)
  exact (not_le_of_gt hs) (he.trans (ht i x hx).2)

end PolygonLift.BandPerturbation
#print axioms PolygonLift.BandPerturbation.contact
#print axioms PolygonLift.BandPerturbation.interpolated_variation
