import RadialMoment
import RadialRelative

/-!
# The finite part of the Lp deduction

The premise is the logarithmic slit inequality at s=1/d for an orbit
without collisions on squaring. The rationality test and its arithmetic
hypotheses are proved in the accompanying paper.
-/

namespace Frontier
open Finset

variable {ι : Type*} [Fintype ι]

/-- The slit inequality implies both the second moment and the lower
bound for every finite normalized power mean of order at least two. -/
theorem radial_lp_of_slits (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (ht : ∑ i, t i = 0)
    (h : 1 / (Fintype.card ι : ℝ) ≤
      ∑ i, (radialSlitCost (1 / (Fintype.card ι : ℝ) + 2 * t i) +
            radialSlitCost (1 / (Fintype.card ι : ℝ) + 4 * t i))) :
    (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2) ∧
    ∀ p : ℝ, 2 ≤ p → Real.sqrt (1/10) ≤ (Fintype.card ι : ℝ) *
      (((∑ i, |t i| ^ p) / Fintype.card ι) ^ (1 / p)) := by
  have hq := radial_slit_sum t _ (one_div_pos.mpr (Nat.cast_pos.mpr hd)) h
  have hm := radial_moment t hd ht hq
  exact ⟨hm, fun _ hp => radial_lp t hd hp hm⟩

/-- A single finite place suffices in the non-unit case.
The parameter z is the reciprocal exponent, also allowing zero. -/
theorem radial_finite_place (d e f z : ℝ) (he : 0 < e) (hd : e ≤ d)
    (hf : 1 ≤ f) (hz : 0 ≤ z) (hz' : z ≤ 1) (L : ℝ) (hL : 0 ≤ L) :
    L ≤ d * ((e*f/d) ^ z) * (L/e) := by
  have hd' := he.trans_le hd
  have hm : e / d ≤ 1 := (div_le_one hd').mpr hd
  have h0 := div_pos he hd'
  have hx : e/d ≤ (e*f/d) ^ z := by
    calc
      _ = (e/d) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (e/d) ^ z := Real.rpow_le_rpow_of_exponent_ge h0 hm hz'
      _ ≤ _ := Real.rpow_le_rpow h0.le
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right he.le hf) hd'.le) hz
  calc
    L = d * (e/d) * (L/e) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd'.le)
      (div_nonneg hL he.le)

/-- Turning a bound with the positive part into a degree-uniform lower
bound for the outer second moment, without any norm-one hypothesis. -/
theorem radial_positive_constant {Y L : ℝ} (h : 1/10 - 3/5*L ≤ Y)
    (hcs : L^2 ≤ Y) :
    ((Real.sqrt 19 - 3) / 10)^2 ≤ Y := by
  have hs : (Real.sqrt 19)^2 = 19 := Real.sq_sqrt (by norm_num)
  have hp : 3 ≤ Real.sqrt 19 := by
    nlinarith only [hs, Real.sqrt_nonneg (19 : ℝ)]
  rcases le_total L ((Real.sqrt 19 - 3)/10) with hle|hle
  · nlinarith only [hs, h, hle]
  · exact (pow_le_pow_left₀ (by linarith only [hp]) hle 2).trans hcs

end Frontier

#print axioms Frontier.radial_lp_of_slits
#print axioms Frontier.radial_finite_place
#print axioms Frontier.radial_positive_constant
