import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two test values for the radial window

The two estimates agree at u = 1/4. The critical value for the
weighted lower bound is the positive zero of the second quadratic.
-/

namespace Frontier

noncomputable def radialWindow (a u : ℝ) : ℝ :=
  (a+2*u)^2 + (max (a-2*u) 0)^2 + (a+4*u)^2 + (max (a-4*u) 0)^2

/-- At a = 1 both truncated terms retain their full squares. -/
theorem radial_window_first (u v : ℝ)
    (h : ∀ a : ℝ, 0 < a → 8*a ≤ radialWindow a u + 20*v^2)
    (hu : u ≤ 1/4) : 1/5-2*u^2 ≤ v^2 := by
  have he := h 1 zero_lt_one
  rw [radialWindow, max_eq_left (by linarith : 0 ≤ 1-2*u),
    max_eq_left (by linarith : 0 ≤ 1-4*u)] at he
  linarith only [he]

/-- At a = 4(1-u)/3 only the term with displacement 4u vanishes. -/
theorem radial_window_second (u v : ℝ)
    (h : ∀ a : ℝ, 0 < a → 8*a ≤ radialWindow a u + 20*v^2)
    (hu : 1/4 ≤ u) (hu' : u ≤ 1/3) :
    4/15*(1-u)^2-6/5*u^2 ≤ v^2 := by
  have he := h (4*(1-u)/3) (by linarith)
  rw [radialWindow, max_eq_left (by linarith : 0 ≤ 4*(1-u)/3-2*u),
    max_eq_right (by linarith : 4*(1-u)/3-4*u ≤ 0)] at he
  linarith only [he]

/-- The first quadratic is decreasing through the first interval.
The second is decreasing up to the positive zero of its correction. -/
theorem radial_window_of_bounds (u v l : ℝ) (hu : 0 ≤ u)
    (hl : 5/(6+2*Real.sqrt 2) ≤ l) (hl' : l ≤ 1)
    (h₁ : u ≤ 1/4 → 1/5-2*u^2 ≤ v^2)
    (h₂ : 1/4 ≤ u → u ≤ 1/3 → 4/15*(1-u)^2-6/5*u^2 ≤ v^2) :
    2/(3+Real.sqrt 2)^2 ≤ u^2 + l*v^2 := by
  let s := Real.sqrt 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : 4/3 ≤ s := by nlinarith only [hs, hs2]
  have hhi : s ≤ 13/9 := by nlinarith only [hs, hs2]
  have hl0 : 0 ≤ l := (by positivity : (0:ℝ) ≤ 5/(6+2*Real.sqrt 2)).trans hl
  have hlow : 5 ≤ l*(6+2*s) := (div_le_iff₀ (by positivity : 0 < 6+2*s)).mp hl
  have hhalf : 0 ≤ 2*l-1 := by
    linarith only [hlow, mul_le_mul_of_nonneg_left (show 6+2*s ≤ 10 by linarith) hl0]
  let c := (3*s-2)/7
  have hc₁ : 1/4 ≤ c := by unfold c; linarith only [hlo]
  have hc₂ : c ≤ 1/3 := by unfold c; linarith only [hhi]
  have hc0 : 0 ≤ c := by linarith only [hc₁]
  have hval : 2/(3+s)^2 = c^2 := by
    have hc : c*(3+s) = s := by unfold c; linarith only [hs2]
    rw [div_eq_iff (by positivity : (3+s)^2 ≠ 0), ← mul_pow, hc, hs2]
  have hcrit : 0 ≤ 8*l-2*(15-14*l)*c := by
    have ht := mul_le_mul_of_nonneg_right hlow hc0
    unfold c at ht ⊢
    linarith only [ht, congrArg (fun x : ℝ => l*x) hs2]
  have hroot : 4/15*(1-c)^2-6/5*c^2 = 0 := by
    unfold c
    linarith only [hs2]
  have hmid (t : ℝ) (ht : t ≤ c) :
      c^2 ≤ t^2+l*(4/15*(1-t)^2-6/5*t^2) := by
    have hgrad : 0 ≤ 8*l-(15-14*l)*(c+t) := by
      linarith only [hcrit, mul_nonneg (show 0 ≤ 15-14*l by linarith only [hl'])
        (sub_nonneg.mpr ht)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) hgrad,
      congrArg (fun x : ℝ => l*x) hroot]
  change 2/(3+s)^2 ≤ _
  rw [hval]
  rcases le_total c u with hc|hc
  · exact (pow_le_pow_left₀ hc0 hc 2).trans (le_add_of_nonneg_right (mul_nonneg hl0 (sq_nonneg _)))
  rcases le_total u (1/4) with hq|hq
  · have hsq := pow_le_pow_left₀ hu hq 2
    linarith only [hmid (1/4) hc₁, mul_le_mul_of_nonneg_left (h₁ hq) hl0,
      mul_nonneg hhalf (sub_nonneg.mpr hsq)]
  · exact (hmid u hc).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (h₂ hq (hc.trans hc₂)) hl0) _)

/-- The radial inequality at all positive scales implies a uniform
weighted second moment bound. No upper bound on u is needed. -/
theorem radial_window (u v l : ℝ) (hu : 0 ≤ u)
    (hl : 5/(6+2*Real.sqrt 2) ≤ l) (hl' : l ≤ 1)
    (h : ∀ a : ℝ, 0 < a → 8*a ≤ radialWindow a u + 20*v^2) :
    2/(3+Real.sqrt 2)^2 ≤ u^2 + l*v^2 :=
  radial_window_of_bounds u v l hu hl hl'
    (radial_window_first u v h) (radial_window_second u v h)

end Frontier

#print axioms Frontier.radial_window_first
#print axioms Frontier.radial_window_second
#print axioms Frontier.radial_window_of_bounds
#print axioms Frontier.radial_window
