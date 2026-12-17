module
public import ThetaCurve

/-! Reconstruction with two different charts for the removable 0/0 points. -/
@[expose] public section
open Matrix Complex Set Filter Topology
open scoped ENat OnePoint
noncomputable section
namespace PolygonLift.Theta
variable {g : ℕ} {Y : Type} [TopologicalSpace Y]

lemma local_compare {e : OpenPartialHomeomorph Y ℂ} {p : Y}
    {F G : Y → ℂ} {f h : ℂ → ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f (e p)) (hh : AnalyticAt ℂ h (e p))
    (of' : analyticOrderAt f (e p) = (n : ℕ∞))
    (oh : analyticOrderAt h (e p) = (n : ℕ∞))
    (frame : ∀ᶠ z in 𝓝 (e p), ∃ m : ℂ, m ≠ 0 ∧
        F (e.symm z) = m * f z ∧ G (e.symm z) = m * h z) :
    SameOrderAt e p F G := by
  obtain ⟨a,ha,na,ea⟩ := hf.analyticOrderAt_eq_natCast.mp of'
  obtain ⟨b,hb,nb,eb⟩ := hh.analyticOrderAt_eq_natCast.mp oh
  let R := fun z (m : ℂ) => m ≠ 0 ∧ F (e.symm z) = m * f z ∧ G (e.symm z) = m * h z
  refine ⟨n,a,b,fun z => Classical.epsilon (R z),ha,hb,na,nb,?_⟩
  filter_upwards [frame,ea,eb] with z hz ha' hb'
  obtain ⟨hn,h₁,h₂⟩ := Classical.epsilon_spec (show ∃ u, R z u from hz)
  exact ⟨hn,by rw [h₁,ha',smul_eq_mul,mul_assoc],by rw [h₂,hb',smul_eq_mul,mul_assoc]⟩

lemma product_order {x f : ℂ → ℂ} {w c : ℂ} (hx : AnalyticAt ℂ x w)
    (hf : AnalyticAt ℂ f w) (hc : c ≠ 0) :
    analyticOrderAt (fun z => x z * (f z ^ 2 * c ^ 2)) w =
      analyticOrderAt x w + 2 • analyticOrderAt f w := by
  have hh : AnalyticAt ℂ (fun _ => c ^ 2) w := analyticAt_const
  have hn := hh.analyticOrderAt_eq_zero.mpr (pow_ne_zero 2 hc)
  change analyticOrderAt (x * (f ^ 2 * fun _ => c ^ 2)) w = _
  rw [analyticOrderAt_mul hx ((hf.pow 2).mul hh), analyticOrderAt_mul (hf.pow 2) hh,
    hn,add_zero,analyticOrderAt_pow hf]

namespace TorusMap
variable {T : Period g} {U : TorusMap Y T} [DecidableEq Y] {i j : Y}

/-- One theta chart, determined by half-period tests at g−1 common marks
and one additional mark on each side. -/
structure Marking (U : TorusMap Y T) (i j o : Y) where
  S : Finset Y
  card : S.card + 1 = g
  ni : i ∉ S
  nj : j ∉ S
  a : IntVec g
  b : IntVec g
  c : IntVec g
  d : IntVec g
  num : ∀ p ∈ insert i S, character T a b (U.value p) = 0
  den : ∀ p ∈ insert j S, character T c d (U.value p) = 0
  norm₁ : character T a b (U.value o) ≠ 0
  norm₂ : character T c d (U.value o) ≠ 0

namespace Marking
variable {o : Y} (M : Marking U i j o)

def pair : Pair g := ⟨M.a,M.b,M.c,M.d,U.value o⟩

lemma marked_order (deg : U.DegreeAtMostGenus) (a b : IntVec g)
    (nonzero : ∃ p, character T a b (U.value p) ≠ 0)
    (S : Finset Y) (size : S.card = g) (zero : ∀ p ∈ S, character T a b (U.value p) = 0)
    (p : Y) : U.ord a b p = if p ∈ S then 1 else 0 := by
  refine exhaust (U.ord a b) S (by rw [size]; exact deg a b nonzero) ?_ p
  intro q hq ho
  exact ((U.order_zero a b q).mp ho) (zero q hq)

lemma ord₁ (deg : U.DegreeAtMostGenus) (p : Y) :
    U.ord M.a M.b p = if p ∈ insert i M.S then 1 else 0 :=
  marked_order (U := U) deg M.a M.b ⟨o,M.norm₁⟩ _ (by rw [Finset.card_insert_of_notMem M.ni,M.card]) M.num p

lemma ord₂ (deg : U.DegreeAtMostGenus) (p : Y) :
    U.ord M.c M.d p = if p ∈ insert j M.S then 1 else 0 :=
  marked_order (U := U) deg M.c M.d ⟨o,M.norm₂⟩ _ (by rw [Finset.card_insert_of_notMem M.nj,M.card]) M.den p

theorem same_order (X : U.Coordinate i j) (deg : U.DegreeAtMostGenus) (p : Y) :
    SameOrderAt (U.chart p) p (fun y => (X.X y - X.Z y) * left T M.pair (U.value y))
      (fun y => X.X y * right T M.pair (U.value y)) := by
  let k := (if p = j then 2 else 0 : ℕ) + (if p ∈ insert i M.S then 2 else 0)
  have f := U.section_analytic M.a M.b p
  have h := U.section_analytic M.c M.d p
  refine local_compare (f := fun z => X.y p z * (U.sectionAt M.a M.b p z ^ 2 *
    character T M.c M.d (U.value o) ^ 2)) (h := fun z => X.x p z *
    (U.sectionAt M.c M.d p z ^ 2 * character T M.a M.b (U.value o) ^ 2)) k
    ((X.hy p).mul ((f.pow 2).mul analyticAt_const))
    ((X.hx p).mul ((h.pow 2).mul analyticAt_const)) ?_ ?_ ?_
  · rw [product_order (X.hy p) f M.norm₂, X.orderY, ← ord, M.ord₁ deg]
    simp only [k]
    split_ifs <;> norm_num
  · rw [product_order (X.hx p) h M.norm₁, X.orderX, ← ord, M.ord₂ deg]
    simp only [k,Finset.mem_insert]
    by_cases pi : p = i
    · subst p
      by_cases ij : i = j <;> norm_num [M.ni, ij, M.nj]
    · by_cases pj : p = j
      · subst p
        simp [M.nj,pi]
      · simp only [pj,pi]
        split_ifs <;> norm_num
  · filter_upwards [X.frame p,U.agree p] with z hx hu
    obtain ⟨r,hr,hx,hy⟩ := hx
    obtain ⟨m,n,he⟩ := hu
    refine ⟨r * exp (2 * Real.pi * I * common T (U.lift p z) n),
      mul_ne_zero hr (exp_ne_zero _),?_,?_⟩
    · simp only [hy,he,left,pair,squared_shift T U.symm,sectionAt]
      ring
    · simp only [hx,he,right,pair,squared_shift T U.symm,sectionAt]
      ring


theorem usable (deg : U.DegreeAtMostGenus) (ne : i ≠ j) (p : Y) (hp : p ∉ M.S) :
    left T M.pair (U.value p) ≠ 0 ∨ right T M.pair (U.value p) ≠ 0 := by
  by_cases hi : p = i
  · have h : U.ord M.c M.d p = 0 := by rw [M.ord₂ deg]; simp [hi,ne,M.ni]
    exact Or.inr (mul_ne_zero (pow_ne_zero _ ((U.order_zero _ _ _).mp h)) (pow_ne_zero _ M.norm₁))
  · have h : U.ord M.a M.b p = 0 := by rw [M.ord₁ deg]; simp [hi,hp]
    exact Or.inl (mul_ne_zero (pow_ne_zero _ ((U.order_zero _ _ _).mp h)) (pow_ne_zero _ M.norm₂))

/-- The projective algebra, including the point at infinity. -/
theorem homogeneous {x z a b : ℂ} (valid : x ≠ 0 ∨ z ≠ 0) (good : a ≠ 0 ∨ b ≠ 0)
    (eq : (x-z)*a = 2*(x*b)) : fraction a (a-2*b) = fraction x z := by
  have he : a*z = x*(a-2*b) := by linear_combination -eq
  by_cases hz : z = 0
  · have nx := valid.resolve_right (not_not.mpr hz)
    rw [hz,mul_zero] at he
    have d := (mul_eq_zero.mp he.symm).resolve_left nx
    simp [d,hz,fraction]
  · have nd : a-2*b ≠ 0 := by
      intro h
      rw [h,mul_zero] at he
      have ha := (mul_eq_zero.mp he).resolve_right hz
      rw [ha,zero_sub,neg_eq_zero,mul_eq_zero] at h
      exact (good.resolve_left (not_not.mpr ha)) (h.resolve_left (by norm_num))
    rw [fraction_of_ne nd, fraction_of_ne hz,(div_eq_div_iff nd hz).mpr he]

variable [CompactSpace Y] [ConnectedSpace Y]

theorem cross_ratio (X : U.Coordinate i j) (deg : U.DegreeAtMostGenus)
    (norm : X.X o = -X.Z o) (p : Y) :
    (X.X p-X.Z p) * left T M.pair (U.value p) =
      2 * (X.X p * right T M.pair (U.value p)) := by
  have no : X.X o ≠ 0 := by
    rcases X.valid o with h|h
    · exact h
    · rw [norm]; exact neg_ne_zero.mpr h
  refine proportional_of_same_order
    (fun p => (X.X p-X.Z p) * left T M.pair (U.value p))
    (fun p => X.X p * right T M.pair (U.value p))
    (fun p => ⟨U.chart p,U.mem p,M.same_order X deg p⟩) o 2
    (mul_ne_zero no (mul_ne_zero (pow_ne_zero _ M.norm₂) (pow_ne_zero _ M.norm₁))) ?_ p
  simp only [norm,left,right,pair]
  ring

theorem recover (X : U.Coordinate i j) (deg : U.DegreeAtMostGenus)
    (ne : i ≠ j) (norm : X.X o = -X.Z o) (p : Y) (hp : p ∉ M.S) :
    projection T M.pair (U.value p) = fraction (X.X p) (X.Z p) :=
  homogeneous (X.valid p) (M.usable deg ne p hp) (M.cross_ratio X deg norm p)

/-- The two pairs used by the algorithm cover the entire curve. -/
theorem two_charts (N : Marking U i j o) (disj : Disjoint M.S N.S)
    (X : U.Coordinate i j) (deg : U.DegreeAtMostGenus)
    (ne : i ≠ j) (norm : X.X o = -X.Z o) (p : Y) :
    let v := U.value p
    (if left T M.pair v = 0 ∧ right T M.pair v = 0 then projection T N.pair v
      else projection T M.pair v) = fraction (X.X p) (X.Z p) := by
  classical
  intro v
  split
  next h =>
    have hp : p ∈ M.S := by
      by_contra hn
      rcases M.usable deg ne p hn with hk|hk
      · exact hk h.1
      · exact hk h.2
    exact N.recover X deg ne norm p (Finset.disjoint_left.mp disj hp)
  next h =>
    exact homogeneous (X.valid p) (not_and_or.mp h) (M.cross_ratio X deg norm p)

end Marking
end TorusMap
end PolygonLift.Theta
#print axioms PolygonLift.Theta.TorusMap.Marking.two_charts
