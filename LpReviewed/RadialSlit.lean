import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic cost of radial slits

The single-slit expression is the logarithm of the capacity ratio.
Only the real inequalities are proved here. The sum takes the geometric
capacity comparison as an explicit hypothesis.
-/

namespace Frontier
open Finset

private theorem radial_cosh_doubled (x : ℝ) :
    Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_two_mul]
  linarith only [Real.cosh_sq_sub_sinh_sq x]

private theorem radial_cosh_strict {x : ℝ} (hx : x ≠ 0) :
    Real.cosh x < Real.exp (x ^ 2 / 2) := by
  have hc : Real.cosh (x / 2) ^ 2 ≤ Real.exp (x ^ 2 / 4) := by
    calc
      _ ≤ Real.exp ((x / 2) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) 2
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have ht : 1 < Real.exp (x ^ 2 / 4) :=
    Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_ne_zero hx) (by norm_num))
  have he : Real.exp (x ^ 2 / 4) ^ 2 = Real.exp (x ^ 2 / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hdouble := radial_cosh_doubled (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hdouble
  linarith only [hc, he, hdouble, sq_pos_of_pos (sub_pos.mpr ht)]

/-- Strictness of the quadratic bound whenever the slit is nontrivial. -/
theorem radial_slit_strict {s : ℝ} (hs : s ≠ 0) :
    Real.log ((2 + Real.exp s + Real.exp (-s)) / 4) < s ^ 2 / 4 := by
  have he : (2 + Real.exp s + Real.exp (-s)) / 4 = Real.cosh (s / 2) ^ 2 := by
    have hd := radial_cosh_doubled (s / 2)
    rw [show 2 * (s / 2) = s by ring, Real.cosh_eq s] at hd
    linarith only [hd]
  have hl := Real.log_lt_log (Real.cosh_pos _) (radial_cosh_strict (div_ne_zero hs two_ne_zero))
  rw [Real.log_exp] at hl
  rw [he, Real.log_pow]
  norm_num
  linarith only [hl]

/-- Quadratic upper bound on the logarithmic cost of one radial slit. -/
theorem radial_slit (s : ℝ) :
    Real.log ((2 + Real.exp s + Real.exp (-s)) / 4) ≤ s ^ 2 / 4 := by
  by_cases hs : s = 0
  · subst s
    norm_num
  exact (radial_slit_strict hs).le

/-- A strictly positive lower budget implies a strict quadratic inequality. -/
theorem radial_slit_sum_strict {ι : Type*} [Fintype ι] (t : ι → ℝ) (s : ℝ) (hs : 0 < s)
    (h : s ≤ ∑ i, (Real.log ((2 + Real.exp (max (s + 2 * t i) 0) +
        Real.exp (-(max (s + 2 * t i) 0))) / 4) +
      Real.log ((2 + Real.exp (max (s + 4 * t i) 0) +
        Real.exp (-(max (s + 4 * t i) 0))) / 4))) :
    4 * s < ∑ i, ((max (s + 2 * t i) 0)^2 + (max (s + 4 * t i) 0)^2) := by
  let F (x : ℝ) := Real.log ((2 + Real.exp x + Real.exp (-x)) / 4)
  let A (i : ι) := max (s + 2 * t i) 0
  let B (i : ι) := max (s + 4 * t i) 0
  change s ≤ ∑ i, (F (A i) + F (B i)) at h
  have hpos : ∃ i, 0 < F (A i) + F (B i) := by
    by_contra! hn
    exact hs.not_ge (h.trans (sum_nonpos fun i _ => hn i))
  have hQ : ∑ i, (F (A i) + F (B i)) < ∑ i, ((A i)^2 + (B i)^2) / 4 := by
    apply sum_lt_sum
    · intro i _
      rw [add_div]
      exact add_le_add (radial_slit _) (radial_slit _)
    · obtain ⟨i, hi⟩ := hpos
      refine ⟨i, mem_univ _, ?_⟩
      rw [add_div]
      by_cases ha : A i = 0
      · have hb : B i ≠ 0 := by
          intro hz
          unfold F at hi
          rw [ha, hz] at hi
          norm_num at hi
        exact add_lt_add_of_le_of_lt (radial_slit _) (radial_slit_strict hb)
      exact add_lt_add_of_lt_of_le (radial_slit_strict ha) (radial_slit _)
  simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv] at hQ
  rw [mul_comm]
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (h.trans_lt hQ)

/-- Nonstrict form for a subsequent moment estimate. -/
theorem radial_slit_sum {ι : Type*} [Fintype ι] (t : ι → ℝ) (s : ℝ) (hs : 0 < s)
    (h : s ≤ ∑ i, (Real.log ((2 + Real.exp (max (s + 2 * t i) 0) +
        Real.exp (-(max (s + 2 * t i) 0))) / 4) +
      Real.log ((2 + Real.exp (max (s + 4 * t i) 0) +
        Real.exp (-(max (s + 4 * t i) 0))) / 4))) :
    4 * s ≤ ∑ i, ((max (s + 2 * t i) 0)^2 + (max (s + 4 * t i) 0)^2) :=
  (radial_slit_sum_strict t s hs h).le

end Frontier

#print axioms Frontier.radial_slit
#print axioms Frontier.radial_slit_strict
#print axioms Frontier.radial_slit_sum
#print axioms Frontier.radial_slit_sum_strict
