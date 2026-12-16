import RadialCheb
import RadialRelative

namespace Frontier

/-- Passage from the elementary one-ray polynomial bound to logarithmic
cost, including the case of a ray inside the disk. -/
theorem radial_scale_exp (R : ℝ) (b : ℂ) (hR : 0 < R) (hb : b ≠ 0) :
    radialScale R b / R = Real.exp (radialSlitCost (Real.log (‖b‖/R))) := by
  have hp : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have he : Real.exp (max (Real.log (‖b‖ / R)) 0) = max R ‖b‖ / R := by
    rcases le_total R ‖b‖ with h|h
    · rw [max_eq_right h, max_eq_left (Real.log_nonneg ((one_le_div hR).mpr h)),
        Real.exp_log (div_pos hp hR)]
    · rw [max_eq_left h,
          max_eq_right (Real.log_nonpos (div_pos hp hR).le ((div_le_one hR).mpr h)),
          Real.exp_zero, div_self hR.ne']
  have hB : 0 < max R ‖b‖ := hR.trans_le (le_max_left _ _)
  unfold radialSlitCost radialScale
  rw [Real.exp_log (by positivity),Real.exp_neg,he,inv_div]
  field_simp

theorem radial_scale_pow_exp (s : ℝ) (z : ℂ) (hz : z ≠ 0) (m : ℕ) :
    radialScale (Real.exp (-s)) (z^m) / Real.exp (-s) =
      Real.exp (radialSlitCost (s + m * Real.log ‖z‖)) := by
  rw [radial_scale_exp _ _ (Real.exp_pos _) (pow_ne_zero m hz), norm_pow,
    Real.log_div (pow_ne_zero m (norm_ne_zero_iff.mpr hz)) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, sub_neg_eq_add, add_comm]

end Frontier

#print axioms Frontier.radial_scale_exp
#print axioms Frontier.radial_scale_pow_exp
