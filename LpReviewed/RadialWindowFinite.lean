import RadialWindowUnit
import RadialWindow
import RadialEnvelopeUnit

/-! A nonasymptotic estimate for a split logarithmic orbit. -/
namespace Frontier
open Finset Module

private theorem window_scale (b a u : ℝ) (hb : 0 < b) :
    radialWindowCost (b*a) u = b^2 * radialWindow a (u/b) := by
  have hm (x : ℝ) : max (b*x) 0 = b*max x 0 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hb.le h),mul_zero]
    · rw [max_eq_left h,max_eq_left (mul_nonneg hb.le h)]
  have he (k : ℝ) : max (b*a-k*u) 0 = b*max (a-k*(u/b)) 0 := by
    rw [← hm, show b*(a-k*(u/b))=b*a-k*u by field_simp]
  unfold radialWindowCost radialQuadratic radialWindow
  rw [he 2, he 4]
  field_simp
  ring

theorem radial_window_finite (u v T l : ℝ) (hu : 0 ≤ u) (hT : 0 < T)
    (hl : 5/(6+2*Real.sqrt 2) ≤ l) (hl' : l ≤ 1)
    (h : ∀ a : ℝ, 0 < a → 8*a < radialWindowCost a u + (20+12*a/T)*v^2) :
    2/(3+Real.sqrt 2)^2 * (max (1-3*v^2/(2*T)) 0)^2 ≤ u^2+l*v^2 := by
  let b := 1-3*v^2/(2*T)
  change 2/(3+Real.sqrt 2)^2 * (max b 0)^2 ≤ _
  by_cases hb : 0 < b
  · rw [max_eq_left hb.le]
    have hscale (a : ℝ) (ha : 0 < a) : 8*a ≤ radialWindow a (u/b) + 20*(v/b)^2 := by
      have hba := h (b*a) (by positivity)
      rw [window_scale b a u hb] at hba
      have eq : 8*(b*a) = b^2*(8*a) + (12*(b*a)/T)*v^2 := by
        unfold b
        field_simp
        ring
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
      rw [mul_add, show b^2*(20*(v/b)^2) = 20*v^2 by field_simp]
      linarith only [hba, eq]
    have hc := mul_le_mul_of_nonneg_right
      (radial_window (u/b) (v/b) l (div_nonneg hu hb.le) hl hl' hscale) (sq_nonneg b)
    exact hc.trans_eq (by field_simp)
  · have hl₀ : 0 ≤ l := le_trans (by positivity) hl
    rw [max_eq_right (le_of_not_gt hb),zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity

theorem radial_window_unit_finite {K : Type} [Field K] [NumberField K] (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (u v T : ℝ) (hu : 0 ≤ u) (hT : 0 < T)
    (l : ℝ) (hl : 5/(6+2*Real.sqrt 2) ≤ l) (hl' : l ≤ 1) :
    let d := (finrank ℚ K:ℝ)
    let y := fun σ : K →ₐ[ℚ] ℂ => d*|Real.log ‖σ a‖|
    (∑ σ, (if y σ ≤ T then y σ else 0)^2) = d*u^2 →
    (∑ σ, (y σ)^2) = d*(u^2+v^2) →
    2/(3+Real.sqrt 2)^2 * (max (1-3*v^2/(2*T)) 0)^2 ≤ u^2+l*v^2 := by
  intro _ _ he hv
  exact radial_window_finite u v T l hu hT hl hl' (radial_window_unit a ha hi hz ht u v T hu hT he hv)

end Frontier

#print axioms Frontier.radial_window_finite
#print axioms Frontier.radial_window_unit_finite
