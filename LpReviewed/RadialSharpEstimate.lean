import RadialSharpProfile
import Mathlib.Tactic.FieldSimp

namespace Frontier

private theorem scaled_prof (w s u v : ℝ) (hw : 0 < w) (hs : 0 < s)
    (hp : ∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2) :
    8*w*s ≤ radialWindow s (w*u) + 20*w^2*v^2 := by
  have h := mul_le_mul_of_nonneg_left (hp (s/w) (by positivity)) (sq_nonneg w)
  have hcut (k : ℝ) : max (s-k*(w*u)) 0 = w * max (s/w-k*u) 0 := by
    rw [mul_max_of_nonneg _ _ hw.le,mul_zero,mul_sub,mul_div_cancel₀ _ hw.ne']
    ring_nf
  have he : s = w * (s/w) := (mul_div_cancel₀ s hw.ne').symm
  unfold radialWindow at h ⊢
  rw [hcut, hcut]
  conv_lhs => rhs; rw [he]
  rw [show s+2*(w*u)=w*(s/w+2*u) by rw [mul_add,mul_div_cancel₀ _ hw.ne'];ring,
      show s+4*(w*u)=w*(s/w+4*u) by rw [mul_add,mul_div_cancel₀ _ hw.ne'];ring]
  linarith only [h]

private theorem window_both (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*s^2+20*t^2 ≤ radialWindow s t := by
  unfold radialWindow
  linarith only [mul_nonneg hs ht, sq_nonneg (max (s-2*t) 0), sq_nonneg (max (s-4*t) 0)]

theorem sharp_pair_estimate (n w s u v : ℝ) (hn : 0 ≤ n) (hw : 0 < w)
    (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2)
    (hq : 1 + 2*w*(u + Real.sqrt (n+1)*v) < 2*(n/(n+1))*n*w) :
    (4+2*s+8*(w*(u + Real.sqrt (n+1)*v)))*s <
      n*radialWindow s (w*u) + radialWindow s (w*(Real.sqrt (n+1)*v)) := by
  let H := n*radialWindow s (w*u) + radialWindow s (w*(Real.sqrt (n+1)*v))
  have htyp := window_both s (w*u) hs.le (by positivity)
  have hexc := window_both s (w*(Real.sqrt (n+1)*v)) hs.le (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n+1)] at hexc
  have hb : 2*(n+1)*s^2 ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left htyp hn, hexc,
      mul_nonneg hn (sq_nonneg (w*u)), mul_nonneg (show 0 ≤ n+1 by positivity)
        (mul_nonneg (sq_nonneg w) (sq_nonneg v))]
  have hl : 8*n*w*s ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left (scaled_prof w s u v hw hs hp) hn, hexc,
      sq_nonneg s, mul_nonneg (sq_nonneg w) (sq_nonneg v)]
  have ht : 8*(n/(n+1))*n*w*s+2*s^2 ≤ H := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl hn,hb]
  apply lt_of_lt_of_le _ ht
  linarith only [mul_lt_mul_of_pos_right hq hs]

end Frontier
#print axioms Frontier.sharp_pair_estimate
