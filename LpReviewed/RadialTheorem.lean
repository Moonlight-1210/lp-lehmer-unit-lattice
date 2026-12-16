import RadialAbsolute
import RadialExterior

/-!
# The radial second moment for algebraic units

Unconditional statements. K is a number field. Embeddings into ℂ
are counted separately. In particular one can take K = ℚ(a).
-/

namespace Frontier
open Module Finset

variable {K : Type} [Field K] [NumberField K]

/-- The absolute second-moment inequality. -/
theorem radial_unit (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    (1 : ℝ)/10 ≤ (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2 :=
  radial_unit_conditional radial_exterior_estimate a ha hi hz ht

/-- The Lp lower bound in Fili and Miner, Conjecture 1, on the unit
group for every real exponent at least 2. -/
theorem radial_unit_lp (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p : ℝ) (hp : 2 ≤ p) :
    Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ) *
      (((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) / finrank ℚ K) ^ (1 / p)) :=
  radial_unit_lp_conditional radial_exterior_estimate a ha hi hz ht p hp

/-- The endpoint p = infinity, expressed by existence of an embedding. -/
theorem radial_unit_infty (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ) * |Real.log ‖σ a‖| := by
  let u (σ : K →ₐ[ℚ] ℂ) := |Real.log ‖σ a‖|
  have hne : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card]
    exact finrank_pos
  have : Nonempty (K →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp hne
  obtain ⟨σ,_,hmax⟩ := Finset.exists_max_image univ u univ_nonempty
  refine ⟨σ, ?_⟩
  have hs : (∑ τ : K →ₐ[ℚ] ℂ, (Real.log ‖τ a‖)^2) ≤
      ∑ _ : K →ₐ[ℚ] ℂ, u σ ^ 2 := by
    refine sum_le_sum fun τ hτ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmax τ hτ) _
  rw [sum_const,card_univ,AlgHom.card,nsmul_eq_mul] at hs
  have hb := (radial_unit a ha hi hz ht).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  change 1/10 ≤ ((finrank ℚ K : ℝ) * u σ)^2
  exact hb.trans_eq (by ring)

end Frontier

#print axioms Frontier.radial_unit
#print axioms Frontier.radial_unit_lp
#print axioms Frontier.radial_unit_infty
