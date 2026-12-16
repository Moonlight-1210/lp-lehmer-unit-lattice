import RadialBridge
import RadialOrbit
import RadialTower

namespace Frontier
open Module Finset

/-- The number field form, conditional only on the complex analytic
moment estimate in RadialBridge. The element need not generate K. -/
theorem radial_unit_conditional (ext : RadialExteriorEstimate)
    {K : Type} [Field K] [NumberField K] (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    (1 : ℝ)/10 ≤ (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2 := by
  refine radial_descent ?_ a ha hi hz ht
  intro L _ _ b hb hbi hbz hbt hbinj
  obtain ⟨P,hP,hprod⟩ := radial_orbit_polynomial b hb
  have h := radial_reduced ext P (fun σ : L →ₐ[ℚ] ℂ => σ b) hP hprod
    (fun σ => (map_ne_zero_iff σ σ.injective).mpr hbz) hbinj
    (radial_orbit_exists b hb hbz hbt) (radial_orbit_sum b hb hbi hbz)
  rw [AlgHom.card] at h
  exact h

theorem radial_unit_lp_conditional (ext : RadialExteriorEstimate)
    {K : Type} [Field K] [NumberField K] (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p : ℝ) (hp : 2 ≤ p) :
    Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ) *
      (((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) / finrank ℚ K) ^ (1 / p)) := by
  have hd : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
  have hm := radial_unit_conditional ext a ha hi hz ht
  rw [← AlgHom.card ℚ K ℂ] at hm ⊢
  exact radial_lp (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) hd hp hm

end Frontier

#print axioms Frontier.radial_unit_conditional
#print axioms Frontier.radial_unit_lp_conditional
