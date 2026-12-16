import RadialRoot
import RadialSquare
import RadialNonsquare
import RadialGrowth
import RadialFinal

/-!
# The absolute argument with one analytic input

The input is stated for arbitrary finite families of complex numbers.
It contains no algebraic integrality, rationality or height assumptions.
-/

namespace Frontier
open Polynomial Finset
noncomputable section

def radialCost {ι : Type} [Fintype ι] (z : ι → ℂ) (s : ℝ) : ℝ :=
  -s + ∑ i, (radialSlitCost (s + 2 * Real.log ‖z i‖) +
             radialSlitCost (s + 4 * Real.log ‖z i‖))

/-- The complex analytic estimate for the exterior of a disk with slits.
This proposition is a hypothesis of the conditional theorems below. -/
def RadialExteriorEstimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (z : ι → ℂ) (_ : ∀ i, z i ≠ 0)
    (f : PowerSeries ℂ), PowerSeries.constantCoeff f = 1 →
    f^2 = (((∏ i, (1 - C (z i ^ 2) * X)) *
           (∏ i, (1 - C (z i ^ 4) * X)) : Polynomial ℂ) : PowerSeries ℂ) →
    ∀ s : ℝ, 0 < s →
      ∃ Λ : Polynomial ℂ →ₗ[ℂ] ℂ, (∀ k : ℕ, Λ (X ^ k) = PowerSeries.coeff (k + 1) f) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (B : ℝ) (Q : ℕ → Polynomial ℂ), 0 < B ∧
        (∀ j : ℕ, (Q j).Monic ∧ (Q j).natDegree = j) ∧
        ∀ i j : ℕ, ‖Λ (Q i * Q j)‖ ≤ B * (Real.exp (radialCost z s) * (1 + ε)) ^ (i + j)

variable {ι : Type} [Fintype ι]

/-- Integrality of the chosen square root for any normalized reciprocal
product with integer coefficients. -/
theorem radial_integral_germ (P : Polynomial ℤ) (z : ι → ℂ)
    (hP : P.coeff 0 = 1)
    (hp : P.map (Int.castRingHom ℂ) = ∏ i, (1 - C (z i) * X)) :
    ∃ a : PowerSeries ℤ, PowerSeries.constantCoeff a = 1 ∧
    (PowerSeries.map (Int.castRingHom ℂ) a)^2 =
      (((∏ i, (1 - C (z i ^ 2) * X)) *
        (∏ i, (1 - C (z i ^ 4) * X)) : Polynomial ℂ) : PowerSeries ℂ) := by
  have h₂ : (radialSquare P).coeff 0 = 1 := by rw [radial_square_zero,hP,one_pow]
  have h₄ : (radialSquare (radialSquare P)).coeff 0 = 1 := by
    rw [radial_square_zero,h₂,one_pow]
  obtain ⟨a,ha,he⟩ := radial_sqrt_polynomial _ _ h₂ h₄ (radial_square_four P)
  refine ⟨a,ha,?_⟩
  rw [← _root_.map_pow,he,← polynomial_map_coe,Polynomial.map_mul,
    radial_square_product P z hp,radial_fourth_product P z hp]

/-- An absolute slit inequality with all arithmetic, the formal Hankel
criterion, and the passage from monic moments to determinants included. -/
theorem radial_from_exterior (ext : RadialExteriorEstimate)
    (P : Polynomial ℤ) (z : ι → ℂ) (hP : P.coeff 0 = 1)
    (hp : P.map (Int.castRingHom ℂ) = ∏ i, (1 - C (z i) * X))
    (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective (fun i => (z i)^2))
    (ht : ∃ i, Real.log ‖z i‖ ≠ 0) (s : ℝ) (hs : 0 < s) :
    0 ≤ radialCost z s := by
  obtain ⟨a,ha,he⟩ := radial_integral_germ P z hP hp
  have hirr := radial_nonsquare _ _ he (radial_simple_zero z hz hinj ht)
  have h0 : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) a) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,ha,_root_.map_one]
  obtain ⟨Λ,hΛ,hb⟩ := ext z hz _ h0 he s hs
  have hΛ' (k : ℕ) : Λ (X ^ k) = (PowerSeries.coeff (R := ℤ) (k+1) a : ℂ) := by
    rw [hΛ,PowerSeries.coeff_map,Int.coe_castRingHom]
  exact Real.one_le_exp_iff.mp (radial_hankel_growth_monic a _ (Real.exp_pos _) hirr Λ hΛ' hb)

/-- Product-form absolute theorem without square collisions. -/
theorem radial_reduced (ext : RadialExteriorEstimate)
    (P : Polynomial ℤ) (z : ι → ℂ) (hP : P.coeff 0 = 1)
    (hp : P.map (Int.castRingHom ℂ) = ∏ i, (1 - C (z i) * X))
    (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective (fun i => (z i)^2))
    (ht : ∃ i, Real.log ‖z i‖ ≠ 0) (hsum : ∑ i, Real.log ‖z i‖ = 0) :
    (1 : ℝ) / 10 ≤ (Fintype.card ι : ℝ) * (∑ i, (Real.log ‖z i‖)^2) := by
  have : Nonempty ι := ⟨ht.choose⟩
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hs := radial_from_exterior ext P z hP hp hz hinj ht _
    (one_div_pos.mpr (Nat.cast_pos.mpr hd))
  unfold radialCost at hs
  exact (radial_lp_of_slits (fun i => Real.log ‖z i‖) hd hsum
    (by simpa only [neg_add_eq_sub, sub_nonneg] using hs)).1

end
end Frontier

#print axioms Frontier.radial_integral_germ
#print axioms Frontier.radial_from_exterior
#print axioms Frontier.radial_reduced
