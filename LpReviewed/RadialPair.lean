import RadialSlit
import Mathlib.Analysis.Real.Sqrt

/-!
# A paired quadratic estimate for a unit and its inverse

The two slit inequalities have opposite logarithmic radii.  Pairing
their positive parts before expanding improves the second moment bound.
-/

namespace Frontier
open Finset

private theorem pair_max_sq (x : ℝ) : (max x 0)^2 ≤ x^2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg x

private theorem pair_young (s x : ℝ) :
    (s + x)^2 ≤ (1 + Real.sqrt 2) * s^2 + (1 + Real.sqrt 2 / 2) * x^2 := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [sq_nonneg (Real.sqrt 2 * s - x),
    congrArg (fun a : ℝ => a * x^2) hr2]

private theorem pair_large_slits (s x : ℝ) :
    (max (s + x) 0)^2 + (max (s - x) 0)^2 ≤
      (1 + Real.sqrt 2) * s^2 + (1 + Real.sqrt 2 / 2) * x^2 := by
  rcases le_total 0 (s + x) with hp | hp
  · rw [max_eq_left hp]
    rcases le_total 0 (s - x) with hm | hm
    · rw [max_eq_left hm]
      have hr : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      linarith only [mul_nonneg hp hm, mul_le_mul_of_nonneg_right hr (sq_nonneg s),
        mul_le_mul_of_nonneg_right hr (sq_nonneg x)]
    · rw [max_eq_right hm, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact pair_young s x
  · rw [max_eq_right hp, zero_pow (by decide : 2 ≠ 0), zero_add]
    apply (pair_max_sq _).trans
    simpa only [sub_eq_add_neg, neg_sq] using pair_young s (-x)

private theorem pair_pointwise (s t : ℝ) :
    ((max (s + 2 * t) 0)^2 + (max (s + 4 * t) 0)^2) +
    ((max (s + 2 * (-t)) 0)^2 + (max (s + 4 * (-t)) 0)^2) ≤
      (3 + Real.sqrt 2) * (s^2 + 8 * t^2) := by
  rw [mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  linarith only [pair_max_sq (s + 2 * t), pair_max_sq (s - 2 * t),
    pair_large_slits s (4 * t)]

/-- Joint lower bounds for the slit budgets of both signs force a strict
second moment bound, without a separate zero-sum hypothesis. -/
theorem radial_pair_energy {ι : Type*} [Fintype ι] (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hp : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*t i) 0)^2+(max (s+4*t i) 0)^2))
    (hm : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*(-t i)) 0)^2+(max (s+4*(-t i)) 0)^2)) :
    2/(3+Real.sqrt 2)^2 < (Fintype.card ι : ℝ) * ∑ i, (t i)^2 := by
  let d : ℝ := Fintype.card ι
  let K : ℝ := 3 + Real.sqrt 2
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hK : 0 < K := add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hKd := mul_pos hK hd'
  let s := 4 / (K*d)
  have hs : 0 < s := div_pos (by norm_num) hKd
  have hopt : K*d*s = 4 := mul_div_cancel₀ _ hKd.ne'
  have hsum : 4*s + 4*s < K * (d*s^2 + 8 * ∑ i, (t i)^2) := by
    have h := add_lt_add (hp s hs) (hm s hs)
    rw [← sum_add_distrib] at h
    refine h.trans_le ?_
    calc
      _ ≤ ∑ i, K * (s^2 + 8 * (t i)^2) :=
        sum_le_sum fun i _ => pair_pointwise s (t i)
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hshort : s < 2 * K * ∑ i, (t i)^2 := by
    linarith only [hsum, congrArg (fun a : ℝ => a * s) hopt]
  apply (div_lt_iff₀ (sq_pos_of_pos hK)).mpr
  change 2 < d * (∑ i, (t i)^2) * K^2
  linarith only [hopt, mul_lt_mul_of_pos_left hshort hKd]

end Frontier

#print axioms Frontier.radial_pair_energy
