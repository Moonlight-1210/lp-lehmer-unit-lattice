import RadialTheorem
import RadialSharpAdmissible

/-!
# Descent of the full logarithmic inequalities

The coefficients-of-a-square argument first gives the logarithmic tests
for a family with distinct squares. Doubling the argument of one slit
multiplies the cost by at most four. The multiplicity in a proper field
descent and the doubled radius parameter absorb precisely this factor.
-/
namespace Frontier
open Finset Module IntermediateField
variable {K : Type} [Field K] [NumberField K]

theorem radial_log_slit_eq (x : ℝ) : radialSlitCost x = sharpSlit x := by
  let y := max x 0
  have he : (2 + Real.exp y + Real.exp (-y))/4 = Real.cosh (y/2)^2 := by
    have h := Real.cosh_two_mul (y/2)
    rw [show 2 * (y/2) = y by ring, Real.cosh_eq y] at h
    linarith only [h, Real.cosh_sq_sub_sinh_sq (y/2)]
  change Real.log ((2 + Real.exp y + Real.exp (-y))/4) = 2 * Real.log (Real.cosh (y/2))
  rw [he, Real.log_pow]
  norm_num

theorem radial_log_double (x : ℝ) : sharpSlit (2*x) ≤ 4 * sharpSlit x := by
  let y := max x 0 / 2
  have he : max (2*x) 0 / 2 = 2*y := by
    rw [show max (2*x) 0 = 2*max x 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]]
    unfold y
    ring
  have hb : Real.cosh (2*y) ≤ (Real.cosh y)^4 := by
    linarith only [Real.cosh_two_mul y, Real.cosh_sq_sub_sinh_sq y,
      sq_nonneg ((Real.cosh y)^2 - 1)]
  have hh := Real.log_le_log (Real.cosh_pos _) hb
  rw [Real.log_pow] at hh
  norm_num at hh
  unfold sharpSlit
  rw [he]
  change 2 * Real.log (Real.cosh (2*y)) ≤ 4 * (2 * Real.log (Real.cosh y))
  linarith only [hh]

private theorem log_pair_scale (s u : ℝ) :
    sharpCost (2*s) (2*u) ≤ 4 * sharpCost s u := by
  unfold sharpCost
  rw [show 2*s + 2*(2*u) = 2*(s+2*u) by ring,
      show 2*s + 4*(2*u) = 2*(s+4*u) by ring, mul_add 4]
  exact add_le_add (radial_log_double _) (radial_log_double _)

private theorem log_pair_tower (F : IntermediateField ℚ K) (b : F) (s : ℝ) :
    (∑ σ : K →ₐ[ℚ] ℂ, sharpCost s (Real.log ‖σ (b : K)‖)) =
      (finrank F K : ℝ) * ∑ τ : F →ₐ[ℚ] ℂ, sharpCost s (Real.log ‖τ b‖) := by
  have hh := (radialEmbEquiv F).sum_comp (fun e => sharpCost s (Real.log ‖e.1 b‖))
  rw [Fintype.sum_prod_type] at hh
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hh
  exact hh

/-- All logarithmic scales, without requiring distinct squares or a primitive element. -/
theorem radial_log_descent (a : K) (ha : IsIntegral ℤ a) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (s : ℝ) (hs : 0 < s) :
    s ≤ ∑ σ : K →ₐ[ℚ] ℂ, sharpCost s (Real.log ‖σ a‖) := by
  generalize hn : finrank ℚ K = n
  induction n using Nat.strong_induction_on generalizing K s with
  | h n ih =>
    by_cases h : Function.Injective (fun σ : K →ₐ[ℚ] ℂ => (σ a)^2)
    · obtain ⟨P,hP,hprod⟩ := radial_orbit_polynomial a ha
      have H := radial_from_exterior radial_exterior_estimate P (fun σ : K →ₐ[ℚ] ℂ => σ a)
        hP hprod (fun σ => (map_ne_zero_iff σ σ.injective).mpr hz) h
        (radial_orbit_exists a ha hz ht) s hs
      unfold radialCost at H
      rw [neg_add_eq_sub, sub_nonneg] at H
      simpa only [radial_log_slit_eq, sharpCost] using H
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
    have hind : 2*s ≤ ∑ τ : F →ₐ[ℚ] ℂ, sharpCost (2*s) (Real.log ‖τ b‖) :=
      ih _ hd b hba hbz hbt (2*s) (by positivity) rfl
    have hr' : (2:ℝ) ≤ finrank F K := by exact_mod_cast hr
    have hmul := mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg (α := ℝ) (finrank F K))
    rw [← log_pair_tower] at hmul
    change _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, sharpCost (2*s) (Real.log ‖σ (a^2)‖) at hmul
    simp only [map_pow, norm_pow, Real.log_pow, Nat.cast_ofNat] at hmul
    have H := hmul.trans (sum_le_sum fun σ _ => log_pair_scale s (Real.log ‖σ a‖))
    rw [← mul_sum] at H
    linarith only [H,mul_le_mul_of_nonneg_right hr' hs.le]

/-- The logarithms of an algebraic unit satisfy the complete scalar
admissibility requirements, including the two original logarithmic tests. -/
theorem radial_unit_log_admissible (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    let t := fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖
    (∑ σ, t σ = 0) ∧ ∀ s : ℝ, 0 < s →
      s ≤ ∑ σ, (sharpSlit (s+2*t σ) + sharpSlit (s+4*t σ)) ∧
      s ≤ ∑ σ, (sharpSlit (s+2*(-t σ)) + sharpSlit (s+4*(-t σ))) := by
  intro t
  refine ⟨radial_orbit_sum a ha hi hz, ?_⟩
  intro s hs
  have hit (j : ℕ) (hj : 0 < j) : (a⁻¹)^j ≠ 1 := by
    rw [inv_pow, ne_eq, inv_eq_one]
    exact ht j hj
  refine ⟨radial_log_descent a ha hz ht s hs, ?_⟩
  simpa only [sharpCost, t, map_inv₀, norm_inv, Real.log_inv] using
    radial_log_descent a⁻¹ hi (inv_ne_zero hz) hit s hs

end Frontier

#print axioms Frontier.radial_log_slit_eq
#print axioms Frontier.radial_log_double
#print axioms Frontier.radial_log_descent
#print axioms Frontier.radial_unit_log_admissible
