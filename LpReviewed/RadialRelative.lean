import RadialSlit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Averaged radial inequality with a permutation of places

The logarithmic capacity comparison is an explicit assumption. The second
family of slits is allowed to use a different power and a permutation of the
places. The logarithmic product formula is imposed only on the grand total.
-/

namespace Frontier
open Finset

/-- Logarithmic cost, with a slit inside the reference disk counted as zero. -/
noncomputable def radialSlitCost (x : ℝ) : ℝ :=
  Real.log ((2 + Real.exp (max x 0) + Real.exp (-(max x 0))) / 4)

private theorem radialSlitCost_le (s u x : ℝ) :
    4 * radialSlitCost (s + u * x) ≤ s^2 + (2 * s * u) * x + u^2 * x^2 := by
  have htrunc : (max (s + u * x) 0)^2 ≤ (s + u * x)^2 := by
    rcases le_total 0 (s + u * x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  unfold radialSlitCost
  linarith only [htrunc, radial_slit (max (s + u * x) 0)]

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

private theorem radialSlitCost_avg (t : σ → ι → ℝ) (s u : ℝ)
    (ht : ∑ a, ∑ i, t a i = 0) :
    4 * (∑ a, ∑ i, radialSlitCost (s + u * t a i)) ≤
      (Fintype.card σ : ℝ) * ((Fintype.card ι : ℝ) * s^2) +
        u^2 * (∑ a, ∑ i, (t a i)^2) := by
  calc
    _ ≤ ∑ a, ∑ i, (s^2 + (2 * s * u) * t a i + u^2 * (t a i)^2) := by
      simp only [mul_sum]
      exact sum_le_sum fun a _ => sum_le_sum fun i _ => radialSlitCost_le s u (t a i)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ht,
        mul_zero, add_zero]

/-- The energy bound summed over the places. The permutation of the second
family is removed before applying the signed zero-total assumption. -/
theorem radial_relative_moment [Nonempty ι] (t : σ → ι → ℝ) (e : Equiv.Perm σ)
    {u v : ℝ} (ht : ∑ a, ∑ i, t a i = 0)
    (h : (Fintype.card σ : ℝ) * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ a, ∑ i, (radialSlitCost (1 / (Fintype.card ι : ℝ) + u * t a i) +
        radialSlitCost (1 / (Fintype.card ι : ℝ) + v * t (e a) i))) :
    2 * (Fintype.card σ : ℝ) ≤ (u^2 + v^2) * Fintype.card ι *
      (∑ a, ∑ i, (t a i)^2) := by
  let d := (Fintype.card ι : ℝ)
  let s := (1 : ℝ) / d
  let n := (Fintype.card σ : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hs : d * s = 1 := by unfold s; field_simp
  have he := Equiv.sum_comp e (fun a => ∑ i, radialSlitCost (s + v * t a i))
  change n * s ≤ ∑ a, ∑ i, (radialSlitCost (s + u * t a i) +
    radialSlitCost (s + v * t (e a) i)) at h
  simp only [sum_add_distrib] at h
  rw [he] at h
  have h' : 4 * (n * s) ≤ 2 * n * (d * s^2) +
      (u^2 + v^2) * (∑ a, ∑ i, (t a i)^2) := by
    linarith only [h, radialSlitCost_avg t s u ht, radialSlitCost_avg t s v ht]
  change 2 * n ≤ (u^2 + v^2) * d * (∑ a, ∑ i, (t a i)^2)
  linarith only [mul_le_mul_of_nonneg_left h' hd.le, congrArg (fun z : ℝ => n*z) hs,
    congrArg (fun z : ℝ => n*z^2) hs]

/-- A bound on both dilation exponents gives a uniform relative
root-mean-square lower bound. -/
theorem radial_relative_rms [Nonempty σ] [Nonempty ι] (t : σ → ι → ℝ) (e : Equiv.Perm σ)
    {u v : ℝ} (ht : ∑ a, ∑ i, t a i = 0)
    (h : (Fintype.card σ : ℝ) * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ a, ∑ i, (radialSlitCost (1 / (Fintype.card ι : ℝ) + u * t a i) +
        radialSlitCost (1 / (Fintype.card ι : ℝ) + v * t (e a) i)))
    {q : ℝ} (hu : 0 < u) (hv : 0 < v) (huq : u ≤ q^2) (hvq : v ≤ q^2) :
    1 / q^2 ≤ (Fintype.card ι : ℝ) *
      Real.sqrt ((∑ a, ∑ i, (t a i)^2) / ((Fintype.card σ : ℝ) * Fintype.card ι)) := by
  let d := (Fintype.card ι : ℝ)
  let n := (Fintype.card σ : ℝ)
  let A := (∑ a, ∑ i, (t a i)^2)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 < q^2 := hu.trans_le huq
  have hu' := pow_le_pow_left₀ hu.le huq 2
  have hv' := pow_le_pow_left₀ hv.le hvq 2
  have hm : n ≤ (q^2)^2 * d * A := by
    have h₁ : 2 * n ≤ (u^2 + v^2) * d * A := radial_relative_moment t e ht h
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add hu' hv') hd.le) hA
    linarith only [h₁, h₂]
  have hsq : (1 / q^2)^2 ≤ d^2 * (A / (n*d)) := by
    rw [div_pow, one_pow]
    rw [div_le_iff₀ (pow_pos hq 2), ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos hn hd)]
    linarith only [mul_le_mul_of_nonneg_right hm hd.le]
  have hr := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (div_nonneg zero_le_one hq.le), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hd.le] at hr
  exact hr

end Frontier

#print axioms Frontier.radial_relative_moment
#print axioms Frontier.radial_relative_rms
