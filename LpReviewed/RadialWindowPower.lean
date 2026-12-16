import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncating a finite power mean below the second moment

For a nonnegative family with normalized p-th moment at most one,
we compare its truncated second moment and the remaining tail with
the p-th moment. The estimate includes both endpoints of [1,2].
-/

namespace Frontier
open Finset

private theorem window_square_le {x L p : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    (hp : 0 < p) (hp' : p ≤ 2) : x^2 ≤ x^p * L^(2-p) := by
  have hq := sub_nonneg.mpr hp'
  calc
    x^2 = x^p * x^(2-p) := by
      rw [← Real.rpow_add_of_nonneg hx hp.le hq, add_sub_cancel, Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxL hq)
      (Real.rpow_nonneg hx _)

private theorem window_square_global {x d p : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (hp : 0 < p) (hp' : p ≤ 2) (hxd : x^p ≤ d) :
    d^((p-2)/p) * x^2 ≤ x^p := by
  have hmax : x ≤ d^(1/p) := by
    rw [one_div]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hxd (inv_nonneg.mpr hp.le)
    rwa [Real.rpow_rpow_inv hx hp.ne'] at h
  have h := window_square_le hx hmax hp hp'
  rw [← Real.rpow_mul hd.le, show 1/p*(2-p) = -((p-2)/p) by ring,
    Real.rpow_neg hd.le, ← div_eq_mul_inv] at h
  rw [mul_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).mp h

/-- The two normalized second moments of a family split at a threshold.
The loss on the tail depends only on the dimension and the exponent. -/
theorem radial_window_power {ι : Type*} [Fintype ι] (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hd : 0 < Fintype.card ι) (p T : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) (hT : 1 ≤ T) :
    let d := (Fintype.card ι : ℝ)
    let M := (∑ i, y i ^ p)/d
    let g := d ^ ((p-2)/p)
    M ≤ 1 → ∃ u v : ℝ, 0 ≤ u ∧
      (∑ i, (if y i ≤ T then y i else 0)^2) = d*u^2 ∧
      (∑ i, (y i)^2) = d*(u^2+v^2) ∧ v^2 ≤ 1/g ∧ u^2+g*v^2 ≤ M*T^(2-p) := by
  intro d M g hM
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hg : 0 < g := Real.rpow_pos_of_pos hd' _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let P (i : ι) := y i ^ p
  let U (i : ι) := (if y i ≤ T then y i else 0)^2
  let V (i : ι) := (if y i ≤ T then 0 else y i)^2
  have hP (i : ι) : 0 ≤ P i := Real.rpow_nonneg (hy i) _
  have htotal : ∑ i, P i ≤ d := by
    have h := (div_le_iff₀ hd').mp hM
    rwa [one_mul] at h
  have htail (i : ι) : g * V i ≤ P i := by
    unfold V
    split
    · simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using hP i
    · have hi : P i ≤ ∑ j, P j := single_le_sum (fun j _ => hP j) (mem_univ i)
      exact window_square_global (hy i) hd' hp0 hp' (hi.trans htotal)
  have hweighted : (∑ i, U i) + g * (∑ i, V i) ≤ (∑ i, P i) * T^(2-p) := by
    rw [mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    by_cases hi : y i ≤ T
    · simp only [U, V, if_pos hi, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact window_square_le (hy i) hi hp0 hp'
    · simp only [U, if_neg hi, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact (htail i).trans (le_mul_of_one_le_right (hP i)
        (Real.one_le_rpow hT (sub_nonneg.mpr hp')))
  let u := Real.sqrt ((∑ i, U i)/d)
  let v := Real.sqrt ((∑ i, V i)/d)
  have hu : (∑ i, U i) = d*u^2 := by
    unfold u
    rw [Real.sq_sqrt (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hd'.le),
      mul_div_cancel₀ _ hd'.ne']
  have hv : (∑ i, V i) = d*v^2 := by
    unfold v
    rw [Real.sq_sqrt (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hd'.le),
      mul_div_cancel₀ _ hd'.ne']
  refine ⟨u, v, Real.sqrt_nonneg _, hu, ?_, ?_, ?_⟩
  · rw [mul_add, ← hu, ← hv, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : y i ≤ T <;> simp [U, V, hi]
  · apply (le_div_iff₀ hg).mpr
    apply (mul_le_mul_iff_right₀ hd').mp
    calc
      d * (v^2 * g) = g * (∑ i, V i) := by rw [hv]; ring
      _ ≤ ∑ i, P i := by rw [mul_sum]; exact sum_le_sum fun i _ => htail i
      _ ≤ d * 1 := by rw [mul_one]; exact htotal
  · apply (mul_le_mul_iff_right₀ hd').mp
    have hnorm : d*M = ∑ i, P i := mul_div_cancel₀ _ hd'.ne'
    rw [← mul_assoc d M, hnorm]
    rw [hu, hv] at hweighted
    linarith only [hweighted]

end Frontier

#print axioms Frontier.radial_window_power
