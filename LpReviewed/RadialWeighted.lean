import RadialTheorem
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Algebra.BigOperators.Finprod

namespace Frontier
open NumberField Module Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- Mathlib's finite place v includes the local degree in its exponent.
The choice w v = [Kᵥ:ℚₚ] gives the standard normalization.
We allow every weight in the interval (0,[K:ℚ]]. -/
def radialLp (a : K) (w : FinitePlace K → ℝ) (p : ℝ) : ℝ :=
  (finrank ℚ K : ℝ) *
    ((((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) +
        ∑ᶠ v : FinitePlace K, w v * (|Real.log (v a)| / w v) ^ p)
        / finrank ℚ K) ^ (1/p))

theorem radial_log_two : Real.sqrt (1/10) ≤ Real.log 2 := by
  refine le_trans (b := (1:ℝ)/2) (Real.sqrt_le_iff.mpr (by norm_num)) ?_
  exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))

theorem radialLp_of_large_place (a : K) (hz : a ≠ 0)
    (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v) (hd : ∀ v, w v ≤ finrank ℚ K)
    (p : ℝ) (hp : 1 ≤ p) (v : FinitePlace K) :
    |Real.log (v a)| ≤ radialLp a w p := by
  let d := (finrank ℚ K : ℝ)
  let L := |Real.log (v a)|
  let g (u : FinitePlace K) := w u * (|Real.log (u a)| / w u) ^ p
  let T := ∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p
  have hdp : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hpp : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpp' : 0 < 1 / p := one_div_pos.mpr hpp
  have hp1 : 1 / p ≤ 1 := (div_le_iff₀ hpp).mpr (by simpa)
  have hg : Function.HasFiniteSupport g := by
    refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
    intro u hu
    change u a ≠ 1
    intro he
    apply (show g u ≠ 0 from hu)
    unfold g
    rw [he,Real.log_one,abs_zero,zero_div,Real.zero_rpow hpp.ne',mul_zero]
  have hgn (u : FinitePlace K) : 0 ≤ g u :=
    mul_nonneg (hw u).le (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hw u).le) _)
  have hT : 0 ≤ T := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hL : 0 ≤ L/w v := div_nonneg (abs_nonneg _) (hw v).le
  have h₁ := radial_finite_place d (w v) 1 (1/p) (hw v) (hd v) le_rfl
    hpp'.le hp1 L (abs_nonneg _)
  rw [mul_one] at h₁
  calc
    _ ≤ d * (w v/d) ^ (1/p) * (L / w v) := h₁
    _ = d * (g v/d) ^ (1/p) := by
      change _ = d * ((w v * (L / w v)^p)/d) ^ (1/p)
      rw [mul_div_right_comm, Real.mul_rpow (div_nonneg (hw v).le hdp.le)
        (Real.rpow_nonneg hL _), ← Real.rpow_mul hL,
        show p*(1/p) = 1 by field_simp, Real.rpow_one, mul_assoc]
    _ ≤ d * ((T + ∑ᶠ u, g u)/d) ^ (1/p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (hgn v) hdp.le)
        (div_le_div_of_nonneg_right
          ((single_le_finsum v hg hgn).trans (le_add_of_nonneg_left hT)) hdp.le)
        hpp'.le) hdp.le

theorem radialLp_of_unit (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v)
    (p : ℝ) (hp : 2 ≤ p) : Real.sqrt (1/10) ≤ radialLp a w p := by
  refine (radial_unit_lp a ha hi hz ht p hp).trans ?_
  unfold radialLp
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (finsum_nonneg ?_)) (by positivity))
    (one_div_nonneg.mpr (by linarith))) (by positivity)
  exact fun u => mul_nonneg (hw u).le
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hw u).le) _)

end
end Frontier

#print axioms Frontier.radial_log_two
#print axioms Frontier.radialLp_of_large_place
#print axioms Frontier.radialLp_of_unit
