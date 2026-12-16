import RadialAllScales
import RadialEnvelope
import PairedFili

/-!
# A joint estimate for the first and second logarithmic moments
-/
namespace Frontier
open Finset Module
variable {K : Type} [Field K] [NumberField K]

theorem radial_unit_envelopes (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    let u := ∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖|
    let v := Real.sqrt ((finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2)
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → 1 < Real.sqrt (6+4*z^2)*v + (1-z)*u) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1/2 → 1 < Real.sqrt (5+8*z^2)*v + (3/2-2*z)*u) := by
  have hit (j : ℕ) (hj : 0 < j) : (a⁻¹)^j ≠ 1 := by
    rw [inv_pow, ne_eq, inv_eq_one]
    exact ht j hj
  have hd : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
  have hm := radial_all_scales a⁻¹ hi (inv_ne_zero hz) hit
  simp only [map_inv₀, norm_inv, Real.log_inv] at hm
  have h₁ := radial_envelope_first (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) hd
    (radial_all_scales a ha hz ht) hm
  have h₂ := radial_envelope_second (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) hd
    (radial_all_scales a ha hz ht) hm
  simp only [AlgHom.card] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem radial_unit_stability (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    let u := ∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖|
    let v := Real.sqrt ((finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2)
    (1-Real.sqrt 2/2)*(v-u) < (1+3*Real.sqrt 2/2)*v - 1 := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h := (radial_unit_envelopes a ha hi hz ht).1 (Real.sqrt 2/2) (by positivity)
    (by nlinarith [Real.sqrt_nonneg 2])
  have he : Real.sqrt (6 + 4*(Real.sqrt 2/2)^2) = 2*Real.sqrt 2 := by
    rw [show 6 + 4*(Real.sqrt 2/2)^2 = (2*Real.sqrt 2)^2 by linarith only [hr]]
    exact Real.sqrt_sq (by positivity)
  rw [he] at h
  dsimp only
  linarith only [h]

end Frontier

#print axioms Frontier.radial_unit_envelopes
#print axioms Frontier.radial_unit_stability
