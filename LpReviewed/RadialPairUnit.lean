import RadialTheorem
import RadialPair

/-!
# Reciprocal pairing for algebraic units

Using the exterior inequality on both the element and its inverse
preserves a loss on truncation in the fourth-power layer.
-/
namespace Frontier
open Finset Module IntermediateField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

private theorem pair_descent (c : ℝ) (hc0 : 0 ≤ c)
    (red : ∀ {L : Type} [Field L] [NumberField L] (b : L),
      IsIntegral ℤ b → IsIntegral ℤ b⁻¹ → b ≠ 0 →
      (∀ j : ℕ, 0 < j → b^j ≠ 1) →
      Function.Injective (fun σ : L →ₐ[ℚ] ℂ => (σ b)^2) →
      c < radialEnergy b)
    (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    c < radialEnergy a := by
  generalize hn : finrank ℚ K = n
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    by_cases h : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => (σ a)^2)
    · exact red a ha hi hz ht h
    let F := ℚ⟮a^2⟯
    let b : F := ⟨a^2, mem_adjoin_simple_self ℚ (a^2)⟩
    have he : algebraMap F K b = a^2 := rfl
    have hr : 2 ≤ finrank F K := radial_drop_degree a h
    have hp : 0 < finrank ℚ F := finrank_pos
    have hd : finrank ℚ F < n := by
      rw [← hn, ← finrank_mul_finrank ℚ F K]
      exact lt_of_lt_of_le (show finrank ℚ F < finrank ℚ F * 2 by omega)
        (Nat.mul_le_mul_left _ hr)
    have hba : IsIntegral ℤ b := by
      apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
      rw [he]
      exact ha.pow 2
    have hbi : IsIntegral ℤ b⁻¹ := by
      apply (isIntegral_algebraMap_iff (algebraMap F K).injective).mp
      rw [map_inv₀,he,← inv_pow]
      exact hi.pow 2
    have hbz : b ≠ 0 := by
      intro h0
      have he' := congrArg (algebraMap F K) h0
      rw [he, map_zero] at he'
      exact (pow_ne_zero 2 hz) he'
    have hbt (j : ℕ) (hj : 0 < j) : b^j ≠ 1 := by
      intro eq
      apply ht (2*j) (by omega)
      have he' := congrArg (algebraMap F K) eq
      rwa [map_pow,he,← pow_mul,map_one] at he'
    have hind : c < radialEnergy b := ih _ hd b hba hbi hbz hbt rfl
    have hsq : (4 : ℝ) ≤ (finrank F K : ℝ)^2 := by
      have hr' : (2 : ℝ) ≤ finrank F K := by exact_mod_cast hr
      nlinarith
    have hc := radial_tower F b
    change radialEnergy (a^2) = _ at hc
    rw [radial_square_energy] at hc
    have hineq := mul_le_mul_of_nonneg_right hsq (show 0 ≤ radialEnergy b by linarith only [hc0, hind])
    linarith


private theorem pair_budget (a : K) (ha : IsIntegral ℤ a) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1)
    (hinj : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => (σ a)^2))
    (s : ℝ) (hs : 0 < s) :
    4*s < ∑ σ : K →ₐ[ℚ] ℂ, ((max (s+2*Real.log ‖σ a‖) 0)^2 +
      (max (s+4*Real.log ‖σ a‖) 0)^2) := by
  obtain ⟨P,hP,hprod⟩ := radial_orbit_polynomial a ha
  have h := radial_from_exterior radial_exterior_estimate P (fun σ : K →ₐ[ℚ] ℂ => σ a)
    hP hprod (fun σ => (map_ne_zero_iff σ σ.injective).mpr hz) hinj
    (radial_orbit_exists a ha hz ht) s hs
  unfold radialCost at h
  apply radial_slit_sum_strict (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) s hs
  rw [neg_add_eq_sub,sub_nonneg] at h
  exact h

theorem radial_pair_unit (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    2/(3+Real.sqrt 2)^2 < (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2 := by
  refine pair_descent (2/(3+Real.sqrt 2)^2) (by positivity) ?_ a ha hi hz ht
  intro L _ _ b hb hbi hbz hbt hinj
  have hit (j : ℕ) (hj : 0 < j) : (b⁻¹)^j ≠ 1 := by
    rw [inv_pow, ne_eq, inv_eq_one]
    exact hbt j hj
  have hiinj : Function.Injective (fun σ : L →ₐ[ℚ] ℂ => (σ b⁻¹)^2) := by
    intro σ τ he
    simp only [map_inv₀, inv_pow, inv_inj] at he
    exact hinj he
  have hd : 0 < Fintype.card (L →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
  have hm := pair_budget b⁻¹ hbi (inv_ne_zero hbz) hit hiinj
  simp only [map_inv₀, norm_inv, Real.log_inv] at hm
  have h := radial_pair_energy (fun σ : L →ₐ[ℚ] ℂ => Real.log ‖σ b‖) hd
    (pair_budget b hb hbz hbt hinj) hm
  rw [AlgHom.card] at h
  exact h

end
end Frontier

#print axioms Frontier.radial_pair_unit
