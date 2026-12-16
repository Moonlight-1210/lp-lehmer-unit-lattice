import RadialWindowPhi

/-!
# Attainment of the scalar radial window bound

A supporting line to the square of the positive part handles the
truncation at the shorter displacement. This gives a feasible profile
at every scale, including zero, for each of the three weight ranges.
-/

namespace Frontier

private theorem sharp_profile_window (u a : ℝ) (hu : u ≤ 1/3) :
    8*a ≤ radialWindow a u + 20*(4/15*(1-u)^2 - 6/5*u^2) := by
  let A := 4*(1-u)/3
  have hb : 0 ≤ A-2*u := by unfold A; linarith only [hu]
  have ht := mul_le_mul_of_nonneg_left (le_max_left (a-2*u) 0) hb
  unfold radialWindow
  unfold A at ht
  linarith only [ht, sq_nonneg (max (a-2*u) 0 - (4*(1-u)/3-2*u)),
    sq_nonneg (a-4*(1-u)/3), sq_nonneg (max (a-4*u) 0)]

/-- A nonnegative scalar profile achieves the weighted optimum while
satisfying the full family of limiting quadratic inequalities. -/
theorem radial_sharp_profile (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u^2 + l*v^2 = radialPhi l ∧
      ∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2 := by
  unfold radialPhi
  split
  · refine ⟨0, Real.sqrt (1/5), le_rfl, Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/5)]
      ring
    intro a ha
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/5)]
    simp only [radialWindow, mul_zero, sub_zero, add_zero, max_eq_left ha]
    linarith only [sq_nonneg (a-1)]
  let s := Real.sqrt 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  let c := (3*s-2)/7
  have hc : 0 ≤ c := by
    have h : 4/3 ≤ s := by nlinarith only [hs, hs2]
    unfold c
    linarith only [h]
  have hc' : c ≤ 1/3 := by
    have h : s ≤ 13/9 := by nlinarith only [hs, hs2]
    unfold c
    linarith only [h]
  have hroot : 4/15*(1-c)^2 - 6/5*c^2 = 0 := by
    unfold c
    linarith only [hs2]
  split
  · next hmid =>
      have hden : 0 < 15-14*l := by linarith only [hl']
      let u := 4*l/(15-14*l)
      have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hl) hden.le
      have huc : u ≤ c := by
        apply (div_le_iff₀ hden).mpr
        have hlim := (le_div_iff₀ (by positivity : 0 < 6+2*s)).mp hmid
        have hcrit := mul_le_mul_of_nonneg_right hlim hc
        unfold c at hcrit ⊢
        linarith only [hcrit, congrArg (fun x : ℝ => l*x) hs2]
      have hD : 0 ≤ 4/15*(1-u)^2 - 6/5*u^2 := by
        have hsub : (1-c)^2 ≤ (1-u)^2 := pow_le_pow_left₀
          (by linarith only [hc']) (by linarith only [huc]) 2
        linarith only [hroot, hsub, pow_le_pow_left₀ hu huc 2]
      refine ⟨u, Real.sqrt (4/15*(1-u)^2 - 6/5*u^2), hu, Real.sqrt_nonneg _, ?_, ?_⟩
      · rw [Real.sq_sqrt hD]
        apply (eq_div_iff hden.ne').mpr
        have hopt : u*(15-14*l) - 4*l = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hden.ne')
        linarith only [congrArg (fun x : ℝ => x^2) hopt]
      intro a _
      rw [Real.sq_sqrt hD]
      exact sharp_profile_window u a (huc.trans hc')
  · refine ⟨c, 0, hc, le_rfl, ?_, ?_⟩
    · have he : c*(3+s) = s := by unfold c; linarith only [hs2]
      change c^2 + l*(0:ℝ)^2 = 2/(3+s)^2
      rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
        eq_div_iff (by positivity : (3+s)^2 ≠ 0), ← mul_pow, he, hs2]
    intro a _
    have h := sharp_profile_window c a hc'
    rw [hroot] at h
    simpa only [zero_pow (by decide : 2 ≠ 0)] using h

end Frontier

#print axioms Frontier.radial_sharp_profile
