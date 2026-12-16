import RadialCircle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

namespace Frontier
noncomputable section
open Polynomial
open scoped ComplexConjugate

/-- The one-slit logarithmic capacity, without normalizing the disk. -/
def radialScale (R : ℝ) (b : ℂ) : ℝ :=
  (2*R + max R ‖b‖ + R^2 / max R ‖b‖)/4

theorem radial_scale_ge (R : ℝ) (b : ℂ) (hR : 0 < R) :
    R ≤ radialScale R b := by
  let B := max R ‖b‖
  have hB : 0 < B := hR.trans_le (le_max_left _ _)
  change R ≤ (2*R + B + R^2/B)/4
  have h : 2*R - B ≤ R^2/B := by
    rw [le_div_iff₀ hB]
    nlinarith [sq_nonneg (R-B)]
  linarith

theorem radial_scale_pos (R : ℝ) (b : ℂ) (hR : 0 < R) :
    0 < radialScale R b := hR.trans_le (radial_scale_ge R b hR)

private def chRec (P : Polynomial ℂ) (a : ℂ) : ℕ → Polynomial ℂ
  | 0 => C 2
  | 1 => P
  | n+2 => P * chRec P a (n+1) - (C (a^2) * X^2) * chRec P a n

private theorem chRec_degree (P : Polynomial ℂ) (a : ℂ)
    (hm : P.Monic) (hp : P.natDegree = 2) (n : ℕ) :
    (chRec P a n).natDegree = 2*n ∧ (0 < n → (chRec P a n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chRec]
  | one => simp [chRec,hm,hp]
  | more n ih ih' =>
    rw [chRec]
    have hm' := ih'.2 (by omega)
    have hdeg : (P * chRec P a (n+1)).natDegree = 2 + 2*(n+1) := by
      rw [natDegree_mul hm.ne_zero hm'.ne_zero, hp, ih'.1]
    have hlt : ((C (a^2) * X^2) * chRec P a n).natDegree <
        (P * chRec P a (n+1)).natDegree := by
      rw [hdeg]
      refine lt_of_le_of_lt (natDegree_mul_le_of_le
        (natDegree_C_mul_X_pow_le (a^2) 2) ih.1.le) ?_
      omega
    exact ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt,hdeg]; omega,
      fun _ => (hm.mul hm').sub_of_left (degree_lt_degree hlt)⟩

private theorem chTrig (n : ℕ) (t : ℝ) :
    2 * Real.cos t * (2 * Real.cos (((n+1:ℕ):ℝ)*t)) - 2 * Real.cos ((n:ℝ)*t)
    = 2 * Real.cos (((n+2:ℕ):ℝ)*t) := by
  have eq := Real.cos_add_cos (((n+2:ℕ):ℝ)*t) ((n:ℝ)*t)
  rw [show (((n+2:ℕ):ℝ)*t + (n:ℝ)*t)/2 = ((n+1:ℕ):ℝ)*t by push_cast; ring,
      show (((n+2:ℕ):ℝ)*t - (n:ℝ)*t)/2 = t by push_cast; ring] at eq
  linarith

private theorem chRec_eval (P : Polynomial ℂ) (a z : ℂ) (t : ℝ)
    (he : P.eval z = (a*z) * ((2 * Real.cos t : ℝ) : ℂ)) (n : ℕ) :
    (chRec P a n).eval z = (a*z)^n * ((2 * Real.cos ((n:ℝ)*t) : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chRec]
  | one => simpa [chRec] using he
  | more n ih ih' =>
    rw [chRec, eval_sub, eval_mul, eval_mul, eval_mul, eval_C, eval_pow, eval_X, ih, ih', he,
        ← chTrig n t]
    push_cast
    ring

private def chFirst (R c : ℝ) (v : ℂ) : Polynomial ℂ :=
  X^2 - C (((2*(c-R):ℝ):ℂ)*v) * X + C ((R:ℂ)^2 * v^2)

private theorem chFirst_degree (R c : ℝ) (v : ℂ) :
    (chFirst R c v).Monic ∧ (chFirst R c v).natDegree = 2 := by
  let d := ((2*(c-R):ℝ):ℂ)*v
  let e := (R:ℂ)^2 * v^2
  have hlt : (C d * X).natDegree < (X^2 : Polynomial ℂ).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le d X).trans_lt (by rw [natDegree_X]; decide)
  have hdeg : (X^2 - C d * X).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hm := (monic_X_pow 2).sub_of_left (degree_lt_degree hlt)
  have hc : (C e).natDegree < (X^2 - C d * X).natDegree := by
    rw [natDegree_C, hdeg]; decide
  exact ⟨hm.add_of_left (degree_lt_degree hc),
         (natDegree_add_eq_left_of_natDegree_lt hc).trans hdeg⟩

private theorem chRay_bound (R r B : ℝ) (hR : 0 < R) (hr : R ≤ r) (hB : r ≤ B) :
    r + R^2/r ≤ B + R^2/B := by
  have hr' := hR.trans_le hr
  have hB' := hr'.trans_le hB
  have hsq : R^2 ≤ B*r := by
    rw [sq]
    exact mul_le_mul (hr.trans hB) hr hR.le hB'.le
  have h := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hsq)
  field_simp
  nlinarith

private theorem chJouk (R : ℝ) (b z : ℂ) (hR : 0 < R) (hb : b ≠ 0)
    (hz : ‖z‖ = R ∨ ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t*b) ∧ R ≤ ‖z‖)) :
    ∃ y : ℝ, -2*R ≤ y ∧ y ≤ 4*radialScale R b - 2*R ∧
      z^2 + (R:ℂ)^2 * (b/‖b‖)^2 = (y:ℂ)*(b/‖b‖)*z := by
  let v : ℂ := b/‖b‖
  have hv : ‖v‖ = 1 := by
    rw [show v = b/‖b‖ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hb)]
  have hv0 := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; exact one_ne_zero)
  rcases hz with he|⟨⟨t,ht,ht',htb⟩,he⟩
  · let w := z/v
    have hw : ‖w‖ = R := by rw [show w = z/v from rfl,norm_div,hv,div_one,he]
    have hw0 : w * v = z := div_mul_cancel₀ z hv0
    have hr := Complex.abs_re_le_norm w
    rw [abs_le,hw] at hr
    have hscale := radial_scale_ge R b hR
    refine ⟨2*w.re, by linarith, by linarith, ?_⟩
    have hm : w * (conj w) = (R : ℂ)^2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Complex.ofReal_pow]
    change z^2 + (R:ℂ)^2*v^2 = _*v*z
    rw [← Complex.add_conj, ← hm, ← hw0]
    ring
  · let r := t*‖b‖
    have he' : ‖z‖ = r := by
      rw [htb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [he'] at he
    have hB : r ≤ max R ‖b‖ :=
      (mul_le_of_le_one_left (norm_nonneg b) ht').trans (le_max_right _ _)
    have hpos := hR.trans_le he
    refine ⟨r + R^2/r, by linarith [div_pos (sq_pos_of_pos hR) hpos], ?_, ?_⟩
    · unfold radialScale
      linarith [chRay_bound R r _ hR he hB]
    · have hvb : v * (‖b‖ : ℂ) = b :=
        div_mul_cancel₀ b (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))
      have hvr : z = (r:ℂ)*v := by
        rw [htb, show r = t*‖b‖ from rfl, Complex.ofReal_mul, mul_assoc, mul_comm (‖b‖:ℂ), hvb]
      have hrr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      change z^2 + (R:ℂ)^2*v^2 = _*v*z
      rw [hvr, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow]
      field_simp

private theorem chAngle (R c y : ℝ) (hc : 0 < c) (hy : -2*R ≤ y)
    (hy' : y ≤ 4*c - 2*R) :
    ∃ t : ℝ, y = 2*(c-R) + c*(2*Real.cos t) := by
  let x := (y - 2*(c-R))/(2*c)
  have hp : 0 < 2*c := by positivity
  have hm : -1 ≤ x := (le_div_iff₀ hp).mpr (by linarith)
  have hx : x ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨Real.arccos x, ?_⟩
  rw [Real.cos_arccos hm hx]
  unfold x
  field_simp
  ring

/-- The monic multiple of the Laurent Chebyshev polynomial has degree
twice its order and is uniformly small on the circle and the added ray. -/
theorem radial_cheb_inner (R : ℝ) (b : ℂ) (hR : 0 < R) (hb : b ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ F : Polynomial ℂ, F.Monic ∧ F.natDegree = 2*n ∧
    ∀ z : ℂ, ‖z‖ = R ∨ ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t*b) ∧ R ≤ ‖z‖) →
      ‖F.eval z‖ ≤ 2*(radialScale R b)^n * ‖z‖^n := by
  let v : ℂ := b/‖b‖
  let c := radialScale R b
  have hc : 0 < c := radial_scale_pos R b hR
  have hv : ‖v‖ = 1 := by
    rw [show v = b/‖b‖ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hb)]
  let P := chFirst R c v
  let a : ℂ := (c:ℂ) * v
  have hP := chFirst_degree R c v
  have hf := chRec_degree P a hP.1 hP.2 n
  refine ⟨chRec P a n, hf.2 hn, hf.1, ?_⟩
  intro z hz
  obtain ⟨y,hy,hy',hyz⟩ := chJouk R b z hR hb hz
  obtain ⟨t,ht⟩ := chAngle R c y hc hy hy'
  have he : P.eval z = (a*z) * ((2 * Real.cos t : ℝ) : ℂ) := by
    change z^2 + (R:ℂ)^2*v^2 = (y:ℂ)*v*z at hyz
    unfold P chFirst a
    rw [eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_X,eval_C,eval_C]
    rw [ht,Complex.ofReal_add,Complex.ofReal_mul c] at hyz
    linear_combination hyz
  rw [chRec_eval P a z t he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ha : ‖a*z‖ = c * ‖z‖ := by
    rw [norm_mul, show a = (c:ℂ)*v from rfl, norm_mul, hv, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc]
  calc
    _ ≤ ‖a*z‖^n * (2*1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)) (by positivity)
    _ = _ := by rw [ha, mul_pow]; change _ = 2*c^n*‖z‖^n; ring


/-- The single slit polynomial, with both the boundary estimate and
the exterior estimate used for the remaining factors in a product. -/
theorem radial_cheb (R : ℝ) (b : ℂ) (hR : 0 < R) (hb : b ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ F : Polynomial ℂ, F.Monic ∧ F.natDegree = 2*n ∧
    (∀ z : ℂ, ‖z‖ = R ∨ ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t*b) ∧ R ≤ ‖z‖) →
      ‖F.eval z‖ ≤ 2*(radialScale R b)^n * ‖z‖^n) ∧
    (∀ z : ℂ, R ≤ ‖z‖ → ‖F.eval z‖ ≤ 2*(radialScale R b / R)^n * ‖z‖^(2*n)) := by
  obtain ⟨F,hm,hd,h⟩ := radial_cheb_inner R b hR hb n hn
  refine ⟨F,hm,hd,h,?_⟩
  intro z hz
  have hw (w : ℂ) (he : ‖w‖ = R) : ‖F.eval w‖ ≤ 2*(radialScale R b)^n * R^n := by
    simpa only [he] using h w (.inl he)
  refine (radial_exterior F (2*n) hd R _ hR hw z hz).trans_eq ?_
  rw [div_pow, div_pow, mul_comm 2 n, pow_mul R]
  field_simp

end
end Frontier

#print axioms Frontier.radial_scale_ge
#print axioms Frontier.radial_scale_pos
#print axioms Frontier.radial_cheb_inner
#print axioms Frontier.radial_cheb
