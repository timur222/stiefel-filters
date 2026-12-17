module
public import EllipticSeparation
public import LocalNormalization

/-! # Local degree of the Jacobi map

The determinant identity first established at an ordinary argument extends
to a fixed point of the involution by continuity, without dividing by the
vanishing product. There the product has two simple factors.
-/

@[expose] public section
open Complex Topology Set Filter
open scoped OnePoint ENat
noncomputable section
namespace PolygonLift.Theta
variable {τ s : ℂ} (ht : 0 < τ.im) (hs : s ≠ 0)

include ht hs in
private theorem cross_identity (w z x : ℂ) :
    determinant τ w z * factorPair τ w x = determinant τ w x * factorPair τ w z := by
  let fixed := {v : ℂ | InLattice τ (v+v-1/2)}
  have cf : fixed.Countable := by
    refine (Set.countable_range (fun p : ℤ × ℤ => ((p.1:ℂ)+τ*p.2+1/2)/2)).mono ?_
    rintro v ⟨m,n,h⟩
    exact ⟨(m,n),by dsimp; linear_combination -h / 2⟩
  have eq : EqOn (fun v => determinant τ v z * factorPair τ v x)
      (fun v => determinant τ v x * factorPair τ v z) fixedᶜ := by
    intro v hv
    have hol (y : ℂ) : AnalyticAt ℂ (determinant τ v) y :=
      ((num_analytic ht y).mul analyticAt_const).sub (analyticAt_const.mul (den_analytic ht y))
    have zeros (y : ℂ) (hy : factorPair τ v y = 0) :
        determinant τ v y = 0 ∧ deriv (factorPair τ v) y ≠ 0 :=
      ⟨(cell_det ht hs v y).mp (related_cell s ((pair_zero ht v y).mp hy)),
        pair_simple ht v y hv hy⟩
    obtain ⟨c,hc⟩ := proportional_elliptic ht _ _ hol (pair_analytic ht v) zeros
      (common_multiplier τ v)
    dsimp only
    rw [hc,hc x]
    ring
  have cn : Continuous (num τ) := continuous_iff_continuousAt.mpr fun y =>
    (num_analytic ht y).continuousAt
  have cd : Continuous (den τ) := continuous_iff_continuousAt.mpr fun y =>
    (den_analytic ht y).continuousAt
  have cp : Continuous (num (τ/2)) := continuous_iff_continuousAt.mpr fun y =>
    (num_analytic (by simpa using ht) y).continuousAt
  apply eq.closure _ _ ((cf.dense_compl ℂ) w) <;> unfold determinant factorPair <;> fun_prop

include ht hs in
theorem determinant_product (w : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, determinant τ w z = c * factorPair τ w z := by
  have diff : ∃ x, cell τ s x ≠ cell τ s w := by
    obtain ⟨x,y,h⟩ := cell_nonconstant (s := s) ht
    by_cases e : cell τ s x = cell τ s w
    · exact ⟨y,fun k => h (e.trans k.symm)⟩
    · exact ⟨x,e⟩
  obtain ⟨x,hx⟩ := diff
  have dn : determinant τ w x ≠ 0 := fun h => hx ((cell_det ht hs w x).mpr h)
  have pn : factorPair τ w x ≠ 0 := fun h => hx (related_cell s ((pair_zero ht w x).mp h))
  refine ⟨_,div_ne_zero dn pn,fun z => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff pn]
  exact cross_identity ht hs w z x

include ht in
private theorem branch_product {w : ℂ} (hw : InLattice τ (w+w-1/2)) :
    analyticOrderAt (factorPair τ w) w = 2 := by
  have hp : 0 < (τ/2).im := by simpa using ht
  let f := num (τ/2)
  let a := fun x : ℂ => (x-w)/2
  let b := fun x : ℂ => (x+w-1/2)/2
  have order (r : ℂ → ℂ) (hr : AnalyticAt ℂ r w) (dr : HasDerivAt r (1/2) w)
      (hz : f (r w) = 0) : analyticOrderAt (f ∘ r) w = 1 := by
    have fa : AnalyticAt ℂ f (r w) := num_analytic hp _
    apply (fa.comp hr).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    rw [(fa.differentiableAt.hasDerivAt.comp w dr).deriv]
    exact mul_ne_zero (numerator_simple hp hz) (by norm_num)
  have aa : AnalyticAt ℂ a w := by unfold a; fun_prop
  have ab : AnalyticAt ℂ b w := by unfold b; fun_prop
  have oa := order a aa (((hasDerivAt_id' w).sub_const w).div_const 2)
    (by simp [a,f,num_zero])
  have ob := order b ab ((((hasDerivAt_id' w).add_const w).sub_const (1/2)).div_const 2)
    ((half_num_zero ht _).mpr hw)
  change analyticOrderAt ((f ∘ a) * (f ∘ b)) w = 2
  have fa : AnalyticAt ℂ (f ∘ a) w := (num_analytic hp _).comp aa
  have fb : AnalyticAt ℂ (f ∘ b) w := (num_analytic hp _).comp ab
  rw [analyticOrderAt_mul fa fb,oa,ob,one_add_one_eq_two]

include ht hs in
private theorem ordinary_order {w : ℂ} (hw : cell τ s w ≠ ∞) :
    analyticOrderAt (fun z => planeChart (cell τ s z) - planeChart (cell τ s w)) w =
      analyticOrderAt (factorPair τ w) w := by
  obtain ⟨c,hc,eq⟩ := determinant_product ht hs w
  have hd : den τ w ≠ 0 := by
    intro hz
    apply hw
    change fraction _ (den τ w) = ∞
    simp [fraction,hz]
  let r := fun z => -s * c / (den τ z * den τ w)
  have hr : AnalyticAt ℂ r w := analyticAt_const.div
    ((den_analytic ht w).mul analyticAt_const) (mul_ne_zero hd hd)
  have hn : r w ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hc) (mul_ne_zero hd hd)
  have val (z : ℂ) (h : den τ z ≠ 0) :
      planeChart (cell τ s z) = -s * num τ z / den τ z := by
    change planeChart (fraction (-s * num τ z) (den τ z)) = _
    rw [fraction_of_ne h,planeChart_coe]
  have e : (fun z => planeChart (cell τ s z) - planeChart (cell τ s w)) =ᶠ[𝓝 w]
      r * factorPair τ w := by
    filter_upwards [(den_analytic ht w).continuousAt.eventually_ne hd] with z hz
    rw [val z hz,val w hd,Pi.mul_apply,div_sub_div _ _ hz hd]
    unfold r
    rw [div_mul_eq_mul_div,mul_assoc (-s) c,← eq,determinant]
    ring
  rw [analyticOrderAt_congr e,analyticOrderAt_mul hr (pair_analytic ht w w),
    hr.analyticOrderAt_eq_zero.mpr hn,zero_add]

include ht hs in
/-- All finite fixed classes of the involution have local degree two. -/
theorem cell_order_two {w : ℂ} (hw : cell τ s w ≠ ∞) (h : InLattice τ (w+w-1/2)) :
    analyticOrderAt (fun z => planeChart (cell τ s z) - planeChart (cell τ s w)) w = 2 :=
  (ordinary_order ht hs hw).trans (branch_product ht h)

include ht hs in
/-- Every other finite point is regular. -/
theorem cell_order_one {w : ℂ} (hw : cell τ s w ≠ ∞) (h : ¬InLattice τ (w+w-1/2)) :
    analyticOrderAt (fun z => planeChart (cell τ s z) - planeChart (cell τ s w)) w = 1 := by
  have hz : factorPair τ w w = 0 := (pair_zero ht w w).mpr (Or.inl ⟨0,0,by simp⟩)
  rw [ordinary_order ht hs hw]
  exact (pair_analytic ht w w).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    (pair_simple ht w w h hz)

include ht hs in
/-- The four displayed corners all have order two, whenever finite. -/
theorem corner_order_two {w : ℂ} (hw : cell τ s w ≠ ∞)
    (h : w = 1/4 ∨ w = -1/4 ∨ w = 1/4 + τ/2 ∨ w = -1/4 + τ/2) :
    analyticOrderAt (fun z => planeChart (cell τ s z) - planeChart (cell τ s w)) w = 2 := by
  apply cell_order_two ht hs hw
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,0,by push_cast; ring⟩
  · exact ⟨-1,0,by push_cast; ring⟩
  · exact ⟨0,1,by push_cast; ring⟩
  · exact ⟨-1,1,by push_cast; ring⟩

include ht hs in
/-- Pullback of a finite germ by the actual Jacobi map at a fixed class. -/
theorem cell_pullback {w a : ℂ} {f : ℂ → ℂ} {e : ℕ}
    (hw : cell τ s w ≠ ∞) (h : InLattice τ (w+w-1/2))
    (hf : AnalyticAt ℂ f a) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e)
    (hab : f a = planeChart (cell τ s w)) :
    ∃ z t : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a = 0 ∧ deriv z a ≠ 0 ∧
      AnalyticAt ℂ t w ∧ t w = 0 ∧ deriv t w ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,w), f p.1 = planeChart (cell τ s p.2) ↔ t p.2 ^ 2 = z p.1 ^ e :=
  LocalNormalization.pullback hf ((cell_global ht hs).2.2 w hw) he ho
    (cell_order_two ht hs hw h) hab

include ht hs in
/-- In a joint neighborhood the equation on the sphere has the same normal
form, including equivalence in the direction from the monomial equation. -/
theorem sphere_pullback {w a : ℂ} {f : ℂ → ℂ} {e : ℕ}
    (hw : cell τ s w ≠ ∞) (h : InLattice τ (w+w-1/2))
    (hf : AnalyticAt ℂ f a) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e)
    (hab : (↑(f a) : SphereC) = cell τ s w) :
    ∃ z t : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a = 0 ∧ deriv z a ≠ 0 ∧
      AnalyticAt ℂ t w ∧ t w = 0 ∧ deriv t w ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,w), (↑(f p.1) : SphereC) = cell τ s p.2 ↔ t p.2 ^ 2 = z p.1 ^ e := by
  obtain ⟨z,t,za,z0,zd,ta,t0,td,hp⟩ :=
    cell_pullback ht hs hw h hf he ho (by rw [← hab,planeChart_coe])
  refine ⟨z,t,za,z0,zd,ta,t0,td,?_⟩
  have hn := (cell_global ht hs).1.continuousAt.eventually_ne hw
  filter_upwards [hp,(continuous_snd.tendsto (a,w)).eventually hn] with p heq hne
  obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp hne
  rw [← heq,← hy,planeChart_coe, (OnePoint.coe_injective (X := ℂ)).eq_iff]

include ht hs in
/-- At every other finite value the local relation is a graph. -/
theorem regular_pullback {w a : ℂ} {f : ℂ → ℂ} {e : ℕ}
    (hw : cell τ s w ≠ ∞) (h : ¬InLattice τ (w+w-1/2))
    (hf : AnalyticAt ℂ f a) (he : 0 < e)
    (ho : analyticOrderAt (fun z => f z - f a) a = e)
    (hab : f a = planeChart (cell τ s w)) :
    ∃ z t : ℂ → ℂ, AnalyticAt ℂ z a ∧ z a = 0 ∧ deriv z a ≠ 0 ∧
      AnalyticAt ℂ t w ∧ t w = 0 ∧ deriv t w ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,w), f p.1 = planeChart (cell τ s p.2) ↔ t p.2 = z p.1 ^ e := by
  simpa only [pow_one, Function.comp_apply] using
    LocalNormalization.pullback_orders hf ((cell_global ht hs).2.2 w hw) he ho
      (k := 1) (by decide) (by simpa using cell_order_one ht hs hw h) hab

end PolygonLift.Theta
#print axioms PolygonLift.Theta.cell_order_one
#print axioms PolygonLift.Theta.corner_order_two
#print axioms PolygonLift.Theta.cell_pullback
#print axioms PolygonLift.Theta.sphere_pullback
#print axioms PolygonLift.Theta.regular_pullback
