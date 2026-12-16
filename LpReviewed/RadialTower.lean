import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Frontier
open Module IntermediateField Finset
noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- Each embedding of F has [K:F] extensions to K. -/
def radialEmbEquiv (F : IntermediateField ℚ K) :
    (K →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] ℂ) × Fin (finrank F K) :=
  algHomEquivSigma.trans (Equiv.sigmaEquivProdOfEquiv fun σ : F →ₐ[ℚ] ℂ => by
    letI := σ.toRingHom.toAlgebra
    exact Fintype.equivFinOfCardEq (AlgHom.card F K ℂ))

def radialEnergy (a : K) : ℝ :=
  (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2

theorem radial_tower (F : IntermediateField ℚ K) (b : F) :
    radialEnergy (b : K) = (finrank F K : ℝ)^2 * radialEnergy b := by
  have hs : (∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ (b : K)‖)^2) =
      (finrank F K : ℝ) * ∑ τ : F →ₐ[ℚ] ℂ, (Real.log ‖τ b‖)^2 := by
    have hh := (radialEmbEquiv F).sum_comp
      (fun e => (Real.log ‖e.1 b‖)^2)
    rw [Fintype.sum_prod_type] at hh
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hh
    exact hh
  unfold radialEnergy
  rw [hs, ← finrank_mul_finrank ℚ F K, Nat.cast_mul]
  ring

theorem radial_square_energy (a : K) :
    radialEnergy (a^2) = 4 * radialEnergy a := by
  unfold radialEnergy
  simp only [map_pow, norm_pow, Real.log_pow, Nat.cast_ofNat, mul_pow, ← mul_sum]
  ring

theorem radial_drop_degree (a : K)
    (h : ¬Function.Injective (fun σ : K →ₐ[ℚ] ℂ => (σ a)^2)) :
    2 ≤ finrank ℚ⟮a^2⟯ K := by
  let F := ℚ⟮a^2⟯
  by_contra! hc
  change finrank F K < 2 at hc
  apply h
  intro σ τ he
  apply (radialEmbEquiv F).injective
  apply Prod.ext
  · change σ.domRestrict F = τ.domRestrict F
    apply adjoin_algHom_ext ℚ
    intro x hx
    have hx' : x = a^2 := Set.mem_singleton_iff.mp hx
    subst x
    change σ (a^2) = τ (a^2)
    rw [map_pow,map_pow]
    exact he
  · apply Fin.ext
    have hσ := ((radialEmbEquiv F σ).2).isLt
    have hτ := ((radialEmbEquiv F τ).2).isLt
    omega

/-- Proving the statement without collisions on squaring suffices.
No assumption that a generates the ambient number field is required. -/
theorem radial_descent
    (red : ∀ {L : Type} [Field L] [NumberField L] (b : L),
      IsIntegral ℤ b → IsIntegral ℤ b⁻¹ → b ≠ 0 →
      (∀ j : ℕ, 0 < j → b^j ≠ 1) →
      Function.Injective (fun σ : L →ₐ[ℚ] ℂ => (σ b)^2) →
      (1 : ℝ)/10 ≤ radialEnergy b)
    (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    (1 : ℝ)/10 ≤ radialEnergy a := by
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
    have hind : (1 : ℝ)/10 ≤ radialEnergy b := ih _ hd b hba hbi hbz hbt rfl
    have hsq : (4 : ℝ) ≤ (finrank F K : ℝ)^2 := by
      have hr' : (2 : ℝ) ≤ finrank F K := by exact_mod_cast hr
      nlinarith
    have hc := radial_tower F b
    change radialEnergy (a^2) = _ at hc
    rw [radial_square_energy] at hc
    have hineq := mul_le_mul_of_nonneg_right hsq (show 0 ≤ radialEnergy b by linarith)
    linarith

end
end Frontier

#print axioms Frontier.radial_tower
#print axioms Frontier.radial_square_energy
#print axioms Frontier.radial_drop_degree
#print axioms Frontier.radial_descent
