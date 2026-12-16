import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Frontier

/-- Logarithmic cost of the positive part of a radial slit. -/
noncomputable def sharpSlit (x : ℝ) : ℝ :=
  2 * Real.log (Real.cosh (max x 0 / 2))

/-- A quadratic lower bound at the origin with a linear tail. -/
theorem sharp_slit_lower (x : ℝ) : (max x 0)^2 ≤ (4 + 2 * max x 0) * sharpSlit x := by
  unfold sharpSlit
  have hy := le_max_right x (0 : ℝ)
  generalize max x 0 = y at hy ⊢
  rcases le_total y 4 with h | h
  · have hq : 0 ≤ y / 4 := by linarith
    have hs := pow_le_pow_left₀ hq (Real.self_le_sinh_iff.mpr hq) 2
    have hc : 1 + y^2 / 8 ≤ Real.cosh (y / 2) := by
      have hd := Real.cosh_two_mul (y / 4)
      rw [show 2 * (y / 4) = y / 2 by ring] at hd
      linarith only [hd, hs, Real.cosh_sq_sub_sinh_sq (y / 4)]
    have hp : 0 < 1 + y^2 / 8 := by linarith [sq_nonneg y]
    have hl := (Real.one_sub_inv_le_log_of_pos hp).trans (Real.log_le_log hp hc)
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne'] at hm
    have hb : 1 + y^2 / 8 ≤ 1 + y / 2 := by
      linarith only [mul_nonneg hy (sub_nonneg.mpr h)]
    have hn := Real.log_nonneg (Real.one_le_cosh (y / 2))
    linarith only [hm.trans (mul_le_mul_of_nonneg_right hb hn)]
  · have hc : Real.exp (y / 2) / 2 ≤ Real.cosh (y / 2) := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_pos (-(y / 2))]
    have hl := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hc
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hl
    have hb : y - 2 ≤ 2 * Real.log (Real.cosh (y / 2)) := by
      linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 4 + 2 * y))
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h 2]

end Frontier

#print axioms Frontier.sharp_slit_lower
