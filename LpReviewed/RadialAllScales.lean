import RadialTheorem

/-!
# Positive-part estimates at all scales, including square collisions
-/
namespace Frontier
open Finset Module IntermediateField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

private theorem reduced_budget (a : K) (ha : IsIntegral ℤ a) (hz : a ≠ 0)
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


private def cost (s u : ℝ) := (max (s+2*u) 0)^2+(max (s+4*u) 0)^2

private theorem cost_scale (s u : ℝ) : cost (2*s) (2*u) = 4 * cost s u := by
  unfold cost
  rw [show 2*s + 2*(2*u) = 2*(s+2*u) by ring,
      show 2*s + 4*(2*u) = 2*(s+4*u) by ring]
  have hx (v : ℝ) : max (2*v) 0 = 2*max v 0 := by
    rcases le_total v 0 with h|h
    · rw [max_eq_right h,max_eq_right (by linarith : 2*v ≤ 0),mul_zero]
    · rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ 2*v)]
  rw [hx, hx]
  ring

private theorem cost_tower (F : IntermediateField ℚ K) (b : F) (s : ℝ) :
    (∑ σ : K →ₐ[ℚ] ℂ, cost s (Real.log ‖σ (b : K)‖)) =
      (finrank F K : ℝ) * ∑ τ : F →ₐ[ℚ] ℂ, cost s (Real.log ‖τ b‖) := by
  have hh := (radialEmbEquiv F).sum_comp
    (fun e => cost s (Real.log ‖e.1 b‖))
  rw [Fintype.sum_prod_type] at hh
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hh
  exact hh

theorem radial_all_scales (a : K) (ha : IsIntegral ℤ a) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (s : ℝ) (hs : 0 < s) :
    4*s < ∑ σ : K →ₐ[ℚ] ℂ, ((max (s+2*Real.log ‖σ a‖) 0)^2 +
      (max (s+4*Real.log ‖σ a‖) 0)^2) := by
  change 4*s < ∑ σ : K →ₐ[ℚ] ℂ, cost s (Real.log ‖σ a‖)
  generalize hn : finrank ℚ K = n
  induction n using Nat.strong_induction_on generalizing K s with
  | h n ih =>
    by_cases h : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => (σ a)^2)
    · exact reduced_budget a ha hz ht h s hs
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
    have hind : 4*(2*s) < ∑ τ : F →ₐ[ℚ] ℂ, cost (2*s) (Real.log ‖τ b‖) :=
      ih _ hd b hba hbz hbt (2*s) (by positivity) rfl
    have hr' : (2:ℝ) ≤ finrank F K := by exact_mod_cast hr
    have hmul := mul_lt_mul_of_pos_left hind (by linarith : (0:ℝ) < finrank F K)
    rw [← cost_tower] at hmul
    change _ < ∑ σ : K →ₐ[ℚ] ℂ, cost (2*s) (Real.log ‖σ (a^2)‖) at hmul
    simp only [map_pow, norm_pow, Real.log_pow, Nat.cast_ofNat, cost_scale, ← mul_sum] at hmul
    linarith only [hmul,mul_le_mul_of_nonneg_right hr' hs.le]

end
end Frontier

#print axioms Frontier.radial_all_scales
