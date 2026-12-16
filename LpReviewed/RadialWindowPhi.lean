import RadialWindowFinite

/-!
# The three pieces of the weighted radial window bound

The first piece uses the test value 1 with both squares untruncated.
The second follows by completing the square and comparing at u = 1/4
on the side where the first test is active. The last piece is the
constant bound from the critical zero of the second quadratic.
-/

namespace Frontier

/-- The weighted lower bound for a normalized radial window. -/
noncomputable def radialPhi (l : ℝ) : ℝ :=
  if l ≤ 1/2 then l/5
  else if l ≤ 5/(6+2*Real.sqrt 2) then 4*l*(1-6*l/5)/(15-14*l)
  else 2/(3+Real.sqrt 2)^2

private theorem phi_middle_square (l t : ℝ) (hl : l ≤ 1) :
    4*l*(1-6*l/5)/(15-14*l) ≤ t^2 + l*(4/15*(1-t)^2-6/5*t^2) := by
  rw [div_le_iff₀ (show 0 < 15-14*l by linarith)]
  linarith only [sq_nonneg ((15-14*l)*t-4*l)]

private theorem phi_middle_third (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    4*l*(1-6*l/5)/(15-14*l) ≤ (1/3 : ℝ)^2 := by
  linarith only [phi_middle_square l (1/3) hl', hl]

theorem radial_phi_le (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    radialPhi l ≤ 1/4 := by
  unfold radialPhi
  split
  · linarith only [hl']
  split
  · exact (phi_middle_third l hl hl').trans (by norm_num)
  rw [div_le_iff₀ (by positivity : 0 < (3+Real.sqrt 2)^2)]
  nlinarith only [Real.sqrt_nonneg (2:ℝ), sq_nonneg (Real.sqrt 2)]

theorem radial_phi_nonneg (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    0 ≤ radialPhi l := by
  unfold radialPhi
  split
  · positivity
  split
  · next h =>
      have hlim : l ≤ 5/6 :=
        h.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith only [Real.sqrt_nonneg (2 : ℝ)]))
      have hnum : 0 ≤ 1-6*l/5 := by linarith only [hlim]
      have hden : 0 < 15-14*l := by linarith only [hl']
      exact div_nonneg (mul_nonneg (by positivity) hnum) hden.le
  · positivity

private theorem phi_unscaled (u v l : ℝ) (hu : 0 ≤ u) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : ∀ a : ℝ, 0 < a → 8*a ≤ radialWindow a u + 20*v^2) :
    radialPhi l ≤ u^2+l*v^2 := by
  unfold radialPhi
  split
  · next hhalf =>
      have hsq (x : ℝ) : (max x 0)^2 ≤ x^2 := by
        rcases le_total 0 x with hx|hx
        · rw [max_eq_left hx]
        · rw [max_eq_right hx, zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
      have hv : 1/5-2*u^2 ≤ v^2 := by
        have he := h 1 zero_lt_one
        unfold radialWindow at he
        linarith only [he, hsq (1-2*u), hsq (1-4*u)]
      linarith only [mul_le_mul_of_nonneg_left hv hl,
        mul_nonneg (show 0 ≤ 1-2*l by linarith only [hhalf]) (sq_nonneg u)]
  next hhalf =>
    split
    · rcases le_total u (1/4) with hu₁|hu₁
      · have hv := radial_window_first u v h hu₁
        have hsq := pow_le_pow_left₀ hu hu₁ 2
        linarith only [phi_middle_square l (1/4) hl', mul_le_mul_of_nonneg_left hv hl,
          mul_nonneg (show 0 ≤ 2*l-1 by linarith only [hhalf]) (sub_nonneg.mpr hsq)]
      rcases le_total u (1/3) with hu₂|hu₂
      · exact (phi_middle_square l u hl').trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (radial_window_second u v h hu₁ hu₂) hl) _)
      exact (phi_middle_third l hl hl').trans
        ((pow_le_pow_left₀ (by norm_num) hu₂ 2).trans
          (le_add_of_nonneg_right (mul_nonneg hl (sq_nonneg _))))
    · next hcrit => exact radial_window u v l hu (le_of_not_ge hcrit) hl' h

private theorem phi_scale (b a u : ℝ) (hb : 0 < b) :
    radialWindowCost (b*a) u = b^2 * radialWindow a (u/b) := by
  have he (k : ℝ) : max (b*a-k*u) 0 = b*max (a-k*(u/b)) 0 := by
    rw [mul_max_of_nonneg _ _ hb.le, mul_zero, show b*(a-k*(u/b))=b*a-k*u by field_simp]
  unfold radialWindowCost radialQuadratic radialWindow
  rw [he 2, he 4]
  field_simp
  ring

/-- The finite-scale inequality with the optimized constant for every
weight l in the closed unit interval. -/
theorem radial_window_phi (u v T l : ℝ) (hu : 0 ≤ u) (hT : 0 < T)
    (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : ∀ a : ℝ, 0 < a → 8*a < radialWindowCost a u + (20+12*a/T)*v^2) :
    radialPhi l * (max (1-3*v^2/(2*T)) 0)^2 ≤ u^2+l*v^2 := by
  let b := 1-3*v^2/(2*T)
  change radialPhi l * (max b 0)^2 ≤ _
  by_cases hb : 0 < b
  · rw [max_eq_left hb.le]
    have hscale (a : ℝ) (ha : 0 < a) : 8*a ≤ radialWindow a (u/b) + 20*(v/b)^2 := by
      have hba := h (b*a) (by positivity)
      rw [phi_scale b a u hb] at hba
      have eq : 8*(b*a) = b^2*(8*a) + (12*(b*a)/T)*v^2 := by
        unfold b
        field_simp
        ring
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
      rw [mul_add, show b^2*(20*(v/b)^2) = 20*v^2 by field_simp]
      linarith only [hba, eq]
    have hc := mul_le_mul_of_nonneg_right
      (phi_unscaled (u/b) (v/b) l (div_nonneg hu hb.le) hl hl' hscale) (sq_nonneg b)
    exact hc.trans_eq (by field_simp)
  · rw [max_eq_right (le_of_not_gt hb), zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

end Frontier

#print axioms Frontier.radial_phi_le
#print axioms Frontier.radial_phi_nonneg
#print axioms Frontier.radial_window_phi
