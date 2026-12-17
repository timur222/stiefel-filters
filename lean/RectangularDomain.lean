module
public import EuclideanRectangle

/-! A rectangular fundamental domain for an elliptic double covering.
The two periods are 1 and ih. The second representative of an orbit
is 1/2-z. Both boundary and interior assertions include poles. -/
@[expose] public section
open Set Topology Filter Complex
open scoped OnePoint ComplexConjugate
noncomputable section
namespace PolygonLift.RealFraction

structure EllipticData (f : ℂ → SphereC) (h : ℝ) : Prop where
  pos : 0 < h
  fibre : ∀ z w : ℂ, f z = f w ↔ ∃ m n : ℤ,
    z = w + m + I * (h:ℂ) * n ∨ z = 1/2 - w + m + I * (h:ℂ) * n
  real_eq : ∀ z, f (conj z) = sphereConj (f z)
  cont : Continuous f
  onto : Function.Surjective f
  analytic : ∀ z, f z ≠ ∞ → AnalyticAt ℂ (planeChart ∘ f) z

namespace EllipticData

def box (h : ℝ) : Set ℂ := {z | z.re ∈ Icc (-1/4) (1/4) ∧ z.im ∈ Icc 0 (h/2)}

def core (h : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-1/4) (1/4) ∧ z.im ∈ Ioo 0 (h/2)}

variable {f : ℂ → SphereC} {h : ℝ} (hf : EllipticData f h)

private theorem small_int {m : ℤ} (hm : (-1:ℝ) < m) (hm' : (m:ℝ) < 1) : m = 0 := by
  have h1 : -1 < m := by exact_mod_cast hm
  have h2 : m < 1 := by exact_mod_cast hm'
  omega

private theorem unit_int {m : ℤ} (hm : (0:ℝ) ≤ m) (hm' : (m:ℝ) ≤ 1) :
    m = 0 ∨ m = 1 := by
  have h1 : 0 ≤ m := by exact_mod_cast hm
  have h2 : m ≤ 1 := by exact_mod_cast hm'
  omega

private theorem shift_parts {z w : ℂ} {m n : ℤ} (e : z = w + m + I * (h:ℂ) * n) :
    z.re = w.re + m ∧ z.im = w.im + h * n := by
  subst z
  simp [mul_re,mul_im]

private theorem reflect_parts {z w : ℂ} {m n : ℤ}
    (e : z = 1/2 - w + m + I * (h:ℂ) * n) :
    z.re = 1/2 - w.re + m ∧ z.im = -w.im + h * n := by
  subst z
  simp [mul_re,mul_im]

include hf

/-- No two points of the closed box, even on different sides, are identified. -/
theorem box_inj : InjOn f (box h) := by
  rintro z ⟨⟨zl,zr⟩,⟨zb,zt⟩⟩ w ⟨⟨wl,wr⟩,⟨wb,wt⟩⟩ he
  have hp := hf.pos
  obtain ⟨m,n,e|e⟩ := (hf.fibre z w).mp he
  · obtain ⟨ex,ey⟩ := shift_parts e
    have hm : m = 0 := small_int (by linarith) (by linarith)
    have hn : n = 0 := small_int
      (lt_of_mul_lt_mul_left (by linarith : h*(-1:ℝ) < h*n) hp.le)
      (lt_of_mul_lt_mul_left (by linarith : h*(n:ℝ) < h*1) hp.le)
    simpa [hm,hn] using e
  · obtain ⟨ex,ey⟩ := reflect_parts e
    have hm : -m = 0 ∨ -m = 1 := unit_int
      (by rw [Int.cast_neg]; linarith) (by rw [Int.cast_neg]; linarith)
    have hn : n = 0 ∨ n = 1 := unit_int
      (le_of_mul_le_mul_left (by linarith : h*(0:ℝ) ≤ h*n) hp)
      (le_of_mul_le_mul_left (by linarith : h*(n:ℝ) ≤ h*1) hp)
    apply Complex.ext
    · have hmr := hm.imp (fun e => congrArg (Int.cast (R := ℝ)) e)
        (fun e => congrArg (Int.cast (R := ℝ)) e)
      push_cast at hmr
      rcases hmr with hmr|hmr <;> linarith
    · rcases hn with rfl|rfl <;> push_cast at ey <;> linarith

theorem core_off {z : ℂ} (hz : z ∈ core h) : sphereHeight (f z) ≠ 0 := by
  rintro he
  have hp := hf.pos
  rcases hz with ⟨⟨zl,zr⟩,⟨zb,zt⟩⟩
  have eq : f z = f (conj z) := by rw [hf.real_eq,sphereConj_fixed _ he]
  obtain ⟨m,n,e|e⟩ := (hf.fibre _ _).mp eq
  · have ey := (shift_parts e).2
    rw [conj_im] at ey
    have lo : (0:ℝ) < n := lt_of_mul_lt_mul_left (by linarith : h*(0:ℝ) < h*n) hp.le
    have hi : (n:ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith : h*(n:ℝ) < h*1) hp.le
    exact (ne_of_gt lo) (by exact_mod_cast small_int (m := n) (by linarith) hi)
  · have ex := (reflect_parts e).1
    rw [conj_re] at ex
    have hm : m = 0 := small_int (by linarith) (by linarith)
    rw [hm,Int.cast_zero] at ex
    linarith

theorem box_boundary {z : ℂ} (hz : z ∈ box h) (ho : z ∉ core h) : sphereHeight (f z) = 0 := by
  rcases hz with ⟨⟨zl,zr⟩,⟨zb,zt⟩⟩
  have e : f z = f (conj z) := by
    apply (hf.fibre _ _).mpr
    unfold core at ho
    simp only [mem_ofPred_eq,mem_Ioo] at ho
    by_cases h1 : z.re = -1/4
    · refine ⟨-1,0,Or.inr ?_⟩
      apply Complex.ext <;> simp
      linarith
    by_cases h2 : z.re = 1/4
    · refine ⟨0,0,Or.inr ?_⟩
      apply Complex.ext <;> simp
      linarith
    by_cases h3 : z.im = 0
    · refine ⟨0,0,Or.inl ?_⟩
      apply Complex.ext <;> simp [h3]
    have h4 : z.im = h/2 := by
      by_contra hn
      exact ho ⟨⟨lt_of_le_of_ne zl (Ne.symm h1),lt_of_le_of_ne zr h2⟩,
        ⟨lt_of_le_of_ne zb (Ne.symm h3),lt_of_le_of_ne zt hn⟩⟩
    refine ⟨0,1,Or.inl ?_⟩
    apply Complex.ext <;> simp [mul_re,mul_im]
    linarith
  rw [hf.real_eq] at e
  have hh := congrArg sphereHeight e
  rw [sphereHeight_neg] at hh
  linarith

/-- First reduce by the lattice, then by the involution of the double cover,
then by complex conjugation. This covers the full sphere. -/
theorem box_full (t : SphereC) :
    ∃ z ∈ box h, f z = t ∨ sphereConj (f z) = t := by
  obtain ⟨z,rfl⟩ := hf.onto t
  have hp := hf.pos
  let m := ⌊z.re + 1/4⌋
  let n := ⌊z.im / h + 1/2⌋
  have mx : -1/4 ≤ z.re - m ∧ z.re - m ≤ 3/4 := by
    have le : (m:ℝ) ≤ z.re + 1/4 := Int.floor_le _
    have lt : z.re + 1/4 < (m:ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have my : -h/2 ≤ z.im - h*n ∧ z.im - h*n ≤ h/2 := by
    have le : (n:ℝ) ≤ z.im / h + 1/2 := Int.floor_le _
    have lt : z.im / h + 1/2 < (n:ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := (le_div_iff₀ hp).mp (show (n:ℝ)-1/2 ≤ z.im/h by linarith)
    have h2 := (div_lt_iff₀ hp).mp (show z.im/h < (n:ℝ)+1/2 by linarith)
    constructor <;> linarith
  let w : ℂ := ⟨z.re - m,z.im - h*n⟩
  have ew : f w = f z := by
    refine ((hf.fibre _ _).mpr ⟨m,n,Or.inl ?_⟩).symm
    apply Complex.ext <;> simp [w,mul_re,mul_im]
  have hw : w.re ∈ Icc (-1/4) (3/4) := mx
  have hy : w.im ∈ Icc (-h/2) (h/2) := my
  have reduce : ∃ v : ℂ, f v = f z ∧ v.re ∈ Icc (-1/4) (1/4) ∧ v.im ∈ Icc (-h/2) (h/2) := by
    by_cases hr : w.re ≤ 1/4
    · exact ⟨w,ew,⟨hw.1,hr⟩,hy⟩
    refine ⟨1/2-w, Eq.trans ?_ ew,?_,?_⟩
    · exact (hf.fibre _ _).mpr ⟨0,0,Or.inr (by simp)⟩
    · simp [mem_Icc]
      constructor <;> linarith [hw.2]
    · simp [mem_Icc]
      constructor <;> linarith [hy.1,hy.2]
  obtain ⟨v,hv,hx,hy'⟩ := reduce
  by_cases lo : 0 ≤ v.im
  · exact ⟨v,⟨hx,lo,hy'.2⟩,Or.inl hv⟩
  refine ⟨conj v,⟨?_,?_⟩,Or.inr ?_⟩
  · rwa [conj_re]
  · rw [conj_im]
    constructor <;> linarith [hy'.1]
  · rw [hf.real_eq,sphereConj_inv,hv]

/-- Changing sign in the plane replaces the box by the opposite one.
The orbit relation is preserved since -1/2 and 1/2 differ by a period. -/
theorem opposite : EllipticData (fun z => f (-z)) h := by
  refine ⟨hf.pos,?_,?_,hf.cont.comp continuous_neg,?_,?_⟩
  · intro z w
    rw [hf.fibre]
    constructor <;> rintro ⟨m,n,e|e⟩
    · refine ⟨-m,-n,Or.inl ?_⟩
      rw [← neg_inj,e]
      push_cast
      ring
    · refine ⟨-m-1,-n,Or.inr ?_⟩
      rw [← neg_inj,e]
      push_cast
      ring
    · refine ⟨-m,-n,Or.inl ?_⟩
      rw [e]
      push_cast
      ring
    · refine ⟨-m-1,-n,Or.inr ?_⟩
      rw [e]
      push_cast
      ring
  · intro z
    rw [← map_neg,hf.real_eq]
  · intro t
    obtain ⟨z,hz⟩ := hf.onto t
    exact ⟨-z,by simpa using hz⟩
  · intro z hz
    exact (hf.analytic (-z) hz).comp (analyticAt_id.neg)

end EllipticData
end PolygonLift.RealFraction
#print axioms PolygonLift.RealFraction.EllipticData.box_inj
#print axioms PolygonLift.RealFraction.EllipticData.box_full
