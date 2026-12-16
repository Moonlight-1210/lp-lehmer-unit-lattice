import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Limits in a logarithmic window near the second moment

Only the finite limit of (2 - p) log d and divergence of d are needed.
The coordinates are unrestricted on finite initial segments.
-/

namespace Frontier

open Filter

/-- The subpower cutoff is asymptotically invisible in the exponent 2 - p.
The full degree factor retains the limiting exponential correction. -/
theorem radial_window_limits (d p : ℕ → ℝ) (ell : ℝ)
    (hd : Tendsto d atTop atTop)
    (he : Tendsto (fun n => (2 - p n) * Real.log (d n)) atTop (nhds ell)) :
    let T := fun n => Real.exp (Real.sqrt (Real.log (d n)))
    Tendsto p atTop (nhds 2) ∧
    Tendsto T atTop atTop ∧
    Tendsto (fun n => T n ^ (2 - p n)) atTop (nhds 1) ∧
    Tendsto (fun n => d n ^ ((p n - 2) / p n)) atTop (nhds (Real.exp (-ell / 2))) := by
  have hl : Tendsto (fun n => Real.log (d n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  have hs : Tendsto (fun n => Real.sqrt (Real.log (d n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hl
  have hdiff : Tendsto (fun n => 2 - p n) atTop (nhds 0) := by
    apply (he.div_atTop hl).congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  have hp : Tendsto p atTop (nhds 2) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub hdiff
  refine ⟨hp, Real.tendsto_exp_atTop.comp hs, ?_, ?_⟩
  · have hsmall : Tendsto (fun n => Real.sqrt (Real.log (d n)) * (2 - p n))
        atTop (nhds 0) := by
      apply (he.div_atTop hs).congr'
      filter_upwards with n
      rw [mul_div_assoc, Real.div_sqrt, mul_comm]
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp hsmall
    rw [Real.exp_zero] at hlim
    apply hlim.congr'
    filter_upwards with n
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rfl
  · have hlim := Real.continuous_exp.continuousAt.tendsto.comp
      (he.neg.div hp (by norm_num))
    apply hlim.congr'
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.rpow_def_of_pos hn, ← mul_div_assoc, mul_comm (Real.log (d n)),
      ← neg_sub, neg_mul]
    rfl

end Frontier

#print axioms Frontier.radial_window_limits
