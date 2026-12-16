import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moment of radial logarithms

The input to the estimates here is a finite inequality for the two
positive parts. The geometric derivation of that input is separate.
-/

namespace Frontier
open Finset

variable {ι : Type*} [Fintype ι]

private theorem trunc_sq_le (x : ℝ) : (max x 0)^2 ≤ x^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg x

/-- A lower bound valid before imposing the unit norm identity. -/
theorem radial_raw (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (h : 4 * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ i, ((max (1 / (Fintype.card ι : ℝ) + 2 * t i) 0)^2 +
             (max (1 / (Fintype.card ι : ℝ) + 4 * t i) 0)^2)) :
    (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2) + 3/5 * (∑ i, t i) := by
  let d := (Fintype.card ι : ℝ)
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  let s := (1 : ℝ) / d
  have hu : 4 * s ≤ ∑ i, (2 * s^2 + 12 * s * t i + 20 * (t i)^2) := by
    refine h.trans (sum_le_sum ?_)
    intro i _
    change (max (s + 2 * t i) 0)^2 + (max (s + 4 * t i) 0)^2 ≤ _
    linarith only [trunc_sq_le (s + 2 * t i), trunc_sq_le (s + 4 * t i)]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← mul_sum] at hu
  have hs : d * s = 1 := by unfold s; field_simp
  change 4 * s ≤ d * (2 * s^2) + 12 * s * (∑ i, t i) + 20 * (∑ i, (t i)^2) at hu
  change (1 : ℝ)/10 ≤ d * _ + _
  linarith only [mul_le_mul_of_nonneg_left hu hd'.le, hs, congrArg (fun x : ℝ => x^2) hs,
    congrArg (fun x : ℝ => x * (∑ i, t i)) hs]

/-- The second moment bound for logarithms of conjugate moduli of units. -/
theorem radial_moment (t : ι → ℝ) (hd : 0 < Fintype.card ι) (ht : ∑ i, t i = 0)
    (h : 4 * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ i, ((max (1 / (Fintype.card ι : ℝ) + 2 * t i) 0)^2 +
             (max (1 / (Fintype.card ι : ℝ) + 4 * t i) 0)^2)) :
    (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2) := by
  simpa only [ht, mul_zero, add_zero] using radial_raw t hd h

/-- The second moment implies the corresponding lower bound for the
degree times the normalized Euclidean norm. -/
theorem radial_rms (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hm : (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2)) :
    Real.sqrt (1/10) ≤ (Fintype.card ι : ℝ) *
      Real.sqrt ((∑ i, (t i)^2) / Fintype.card ι) := by
  have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd
  refine (Real.sqrt_le_sqrt hm).trans_eq ?_
  calc
    _ = Real.sqrt ((Fintype.card ι : ℝ)^2 * ((∑ i, (t i)^2) / Fintype.card ι)) := by
        congr 1
        field_simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]

/-- The sum of positive logarithms is half the sum of their absolute
values if the sum of the logarithms vanishes. -/
theorem radial_abs_sum (t : ι → ℝ) (ht : ∑ i, t i = 0) :
    (∑ i, |t i|) = 2 * (∑ i, max (t i) 0) := by
  calc
    _ = ∑ i, (2 * max (t i) 0 - t i) := by
      apply sum_congr rfl
      intro i _
      rcases le_total 0 (t i) with h|h
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ht, sub_zero]

/-- Interpolate the first and maximum norms to majorize the second moment. -/
theorem radial_interpolate (t : ι → ℝ) {L B : ℝ} (ht : ∑ i, t i = 0)
    (hL : ∑ i, max (t i) 0 = L) (hB : ∀ i, |t i| ≤ B) :
    (∑ i, (t i)^2) ≤ 2 * L * B := by
  calc
    _ ≤ ∑ i, |t i| * B := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
    _ = _ := by rw [← sum_mul, radial_abs_sum t ht, hL]

/-- A lower bound for the degree times the two logarithmic parameters. -/
theorem radial_product (t : ι → ℝ) {L B : ℝ} (ht : ∑ i, t i = 0)
    (hL : ∑ i, max (t i) 0 = L) (hB : ∀ i, |t i| ≤ B)
    (hm : (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2)) :
    (1 : ℝ)/20 ≤ (Fintype.card ι : ℝ) * B * L := by
  linarith only [hm, mul_le_mul_of_nonneg_left
    (radial_interpolate t ht hL hB) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- The positive radial logarithms alone satisfy a stronger estimate
in the limit when their sum approaches zero. -/
theorem radial_outer (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (h : 4 * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ i, ((max (1 / (Fintype.card ι : ℝ) + 2 * t i) 0)^2 +
             (max (1 / (Fintype.card ι : ℝ) + 4 * t i) 0)^2)) :
    (1 : ℝ)/10 - 3/5 * (∑ i, max (t i) 0) ≤
      (Fintype.card ι : ℝ) * (∑ i, (max (t i) 0)^2) := by
  apply sub_le_iff_le_add.mpr
  refine radial_raw (fun i => max (t i) 0) hd (h.trans (sum_le_sum ?_))
  intro i _
  apply add_le_add
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) _) le_rfl) _
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max
      (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) _) le_rfl) _

/-- A house bound needs only an upper bound for the signed radial logs. -/
theorem radial_outer_product (t : ι → ℝ) {L B : ℝ} (hd : 0 < Fintype.card ι)
    (hL : ∑ i, max (t i) 0 = L) (hB : ∀ i, t i ≤ B) (hb : 0 ≤ B)
    (h : 4 * (1 / (Fintype.card ι : ℝ)) ≤
      ∑ i, ((max (1 / (Fintype.card ι : ℝ) + 2 * t i) 0)^2 +
             (max (1 / (Fintype.card ι : ℝ) + 4 * t i) 0)^2)) :
    (1 : ℝ)/10 - 3/5 * L ≤ (Fintype.card ι : ℝ) * B * L := by
  rw [← hL, mul_assoc]
  refine (radial_outer t hd h).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (max_le (hB i) hb) (le_max_right _ _)

/-- An equal number of lifts, each of whose radial log is divided by
the fiber size, leaves degree times sum of squares invariant. -/
theorem radial_lift {ν : Type*} [Fintype ν] {q : ℕ}
    (e : ι ≃ ν × Fin q) (t : ι → ℝ) (u : ν → ℝ)
    (ht : ∀ i, u (e i).1 = (q : ℝ) * t i) (hq : 0 < q) :
    (Fintype.card ι : ℝ) * (∑ i, (t i)^2) =
      (Fintype.card ν : ℝ) * (∑ j, (u j)^2) := by
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs : (q : ℝ)^2 * (∑ i, (t i)^2) = (q : ℝ) * (∑ j, (u j)^2) := by
    calc
      _ = ∑ i, (u (e i).1)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [ht, mul_pow]
      _ = ∑ z : ν × Fin q, (u z.1)^2 := e.sum_comp (fun z => (u z.1)^2)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      mul_assoc]
  congr 1
  exact mul_left_cancel₀ hp.ne' (by rw [← mul_assoc, ← sq, hs])

/-- Passage to the normalized real power means at every exponent at least two. -/
theorem radial_lp (t : ι → ℝ) (hd : 0 < Fintype.card ι) {p : ℝ} (hp : 2 ≤ p)
    (hm : (1 : ℝ)/10 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2)) :
    Real.sqrt (1/10) ≤ (Fintype.card ι : ℝ) *
      (((∑ i, |t i| ^ p) / Fintype.card ι) ^ (1 / p)) := by
  let d := (Fintype.card ι : ℝ)
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hp' : 0 < p := by linarith
  have hw : (∑ _ : ι, (1 : ℝ) / d) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change d * (1 / d) = 1
    field_simp
  have hsq (i : ι) : ((t i)^2) ^ (p / 2) = |t i| ^ p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (2 : ℝ) * (p / 2) = p by ring]
  have h := Real.arith_mean_le_rpow_mean univ (fun _ : ι => 1 / d)
    (fun i => (t i)^2) (fun _ _ => div_nonneg zero_le_one hd'.le) hw
    (fun i _ => sq_nonneg (t i)) (show 1 ≤ p / 2 by linarith)
  simp_rw [hsq] at h
  rw [← mul_sum, ← mul_sum, one_div d, inv_mul_eq_div, inv_mul_eq_div] at h
  have hn : 0 ≤ (∑ i, |t i| ^ p) / d :=
    div_nonneg (sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hd'.le
  refine (radial_rms t hd hm).trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn, show (1 : ℝ) / (p / 2) * (1 / 2) = 1 / p by
    field_simp]

end Frontier

#print axioms Frontier.radial_raw
#print axioms Frontier.radial_moment
#print axioms Frontier.radial_rms
#print axioms Frontier.radial_abs_sum
#print axioms Frontier.radial_interpolate
#print axioms Frontier.radial_product

#print axioms Frontier.radial_outer
#print axioms Frontier.radial_outer_product
#print axioms Frontier.radial_lift

#print axioms Frontier.radial_lp
