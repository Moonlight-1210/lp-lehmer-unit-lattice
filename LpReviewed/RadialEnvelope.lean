import RadialPair

/-!
# Two linear envelopes for a paired slit budget

A free parameter bounds the two truncated squares simultaneously.
After summation, choosing the scale to balance the quadratic and
constant terms gives an inequality for the first two absolute moments.
-/

namespace Frontier
open Finset

private theorem envelope_nonneg (s x z : ℝ) (hs : 0 < s) (hx : 0 ≤ x) (hz : z ≤ 1) :
    (max (s + x) 0)^2 + (max (s - x) 0)^2 ≤
      2*s^2 + (2 - 2*z)*s*x + (1 + z^2)*x^2 := by
  rw [max_eq_left (add_nonneg hs.le hx)]
  rcases le_total x s with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hcross := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)) hx
    linarith only [hcross, sq_nonneg ((1-z)*x)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (s-z*x)]

private theorem envelope_scaled (s a t z : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hz : z ≤ 1) :
    (max (s + a*t) 0)^2 + (max (s + a*(-t)) 0)^2 ≤
      2*s^2 + (2 - 2*z)*s*(a*|t|) + (1 + z^2)*(a*t)^2 := by
  have h := envelope_nonneg s (a*|t|) z hs (mul_nonneg ha (abs_nonneg t)) hz
  rw [mul_pow, sq_abs, ← mul_pow] at h
  have heq : (max (s + a*t) 0)^2 + (max (s + a*(-t)) 0)^2 =
      (max (s + a*|t|) 0)^2 + (max (s - a*|t|) 0)^2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, mul_neg, sub_eq_add_neg]
    · rw [abs_of_nonpos ht, mul_neg, sub_neg_eq_add, add_comm]
  exact heq.trans_le h

private theorem envelope_optimize {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (hd : 0 < Fintype.card ι)
    (hp : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*t i) 0)^2+(max (s+4*t i) 0)^2))
    (hm : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*(-t i)) 0)^2+(max (s+4*(-t i)) 0)^2))
    (a b : ℝ) (ha : 0 < a)
    (henv : ∀ s : ℝ, 0 < s → ∀ u : ℝ,
      ((max (s+2*u) 0)^2+(max (s+4*u) 0)^2) +
      ((max (s+2*(-u)) 0)^2+(max (s+4*(-u)) 0)^2) ≤
        4*s^2 + 8*b*s*|u| + 4*a*u^2) :
    1 < Real.sqrt a * Real.sqrt ((Fintype.card ι : ℝ)*∑ i, (t i)^2) + b*∑ i, |t i| := by
  let d : ℝ := Fintype.card ι
  let Q := ∑ i, (t i)^2
  let r := Real.sqrt a * Real.sqrt (d*Q)
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hE : 0 < d*Q := by
    refine lt_trans ?_ (radial_pair_energy t hd hp hm)
    exact div_pos (by norm_num)
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hr : 0 < r := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hE)
  have hr2 : r^2 = a*(d*Q) := by
    unfold r
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hE.le]
  let s := r / d
  have hs : 0 < s := div_pos hr hd'
  have hopt : d*s = r := mul_div_cancel₀ _ hd'.ne'
  have hbalance : s*r = a*Q := by
    apply mul_left_cancel₀ hd'.ne'
    rw [← mul_assoc, hopt, ← sq, hr2]
    ring
  have hsum : 4*s + 4*s < d*(4*s^2) + 8*b*s*(∑ i, |t i|) + 4*a*Q := by
    have h := add_lt_add (hp s hs) (hm s hs)
    rw [← sum_add_distrib] at h
    refine h.trans_le ?_
    calc
      _ ≤ ∑ i, (4*s^2 + 8*b*s*|t i| + 4*a*(t i)^2) :=
        sum_le_sum fun i _ => henv s hs (t i)
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
          ← mul_sum, ← mul_sum]
  change 1 < r + b * ∑ i, |t i|
  apply (mul_lt_mul_iff_right₀ hs).mp
  linarith only [hsum, hbalance, congrArg (fun c : ℝ => c*s) hopt]

/-- Only the longer pair of slits uses the free parameter. -/
theorem radial_envelope_first {ι : Type*} [Fintype ι] (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hp : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*t i) 0)^2+(max (s+4*t i) 0)^2))
    (hm : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*(-t i)) 0)^2+(max (s+4*(-t i)) 0)^2))
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 < Real.sqrt (6+4*z^2) * Real.sqrt ((Fintype.card ι : ℝ)*∑ i, (t i)^2) +
      (1-z)*∑ i, |t i| := by
  refine envelope_optimize t hd hp hm (6+4*z^2) (1-z) ?_ ?_
  · exact add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg hz 2))
  intro s hs u
  linarith only [envelope_scaled s 2 u 1 hs (by norm_num) le_rfl,
    envelope_scaled s 4 u z hs (by norm_num) hz']

/-- The shorter slits use twice the parameter of the longer ones. -/
theorem radial_envelope_second {ι : Type*} [Fintype ι] (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hp : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*t i) 0)^2+(max (s+4*t i) 0)^2))
    (hm : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*(-t i)) 0)^2+(max (s+4*(-t i)) 0)^2))
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    1 < Real.sqrt (5+8*z^2) * Real.sqrt ((Fintype.card ι : ℝ)*∑ i, (t i)^2) +
      (3/2-2*z)*∑ i, |t i| := by
  refine envelope_optimize t hd hp hm (5+8*z^2) (3/2-2*z) ?_ ?_
  · exact add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg hz 2))
  intro s hs u
  linarith only [envelope_scaled s 2 u (2*z) hs (by norm_num) (by linarith only [hz']),
    envelope_scaled s 4 u z hs (by norm_num) (by linarith only [hz'])]

end Frontier

#print axioms Frontier.radial_envelope_first
#print axioms Frontier.radial_envelope_second
