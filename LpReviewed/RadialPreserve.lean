import RadialAverage
import RadialArcsine
import Mathlib.Algebra.Polynomial.Degree.Support

namespace Frontier
open Finset

/-- The discrete averages need only match coefficients through one
more than the degree of the polynomial being tested. -/
theorem radial_preserve (Λ : PowerSeries ℂ → (Polynomial ℂ →ₗ[ℂ] ℂ))
    (hΛ : ∀ f k, Λ f (Polynomial.X ^ k) = PowerSeries.coeff (k+1) f)
    (l : List ℂ) (f : PowerSeries ℂ) (hf : PowerSeries.constantCoeff f = 1)
    (hsq : f^2 = radialAverageProd l) (P : Polynomial ℂ) (C : ℝ)
    (hb : ∀ v : List ℂ, v.length = l.length →
      (∀ z ∈ v, ∃ b ∈ l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ)*b) →
      ∀ h : PowerSeries ℂ, h * radialAverageProd v = f^2 → ‖Λ h P‖ ≤ C) :
    ‖Λ f P‖ ≤ C := by
  obtain ⟨ι,Hι,hι,v,h,hlen,hv,hm,havg⟩ :=
    radial_average l (P.natDegree+1) f hf hsq (radial_arc_scaled _)
  have calcΛ (g : PowerSeries ℂ) :
      Λ g P = ∑ k ∈ range (P.natDegree+1), P.coeff k * PowerSeries.coeff (k+1) g := by
    calc
      _ = Λ g (∑ k ∈ range (P.natDegree+1), Polynomial.C (P.coeff k) * Polynomial.X ^ k) :=
        congrArg (Λ g) P.as_sum_range_C_mul_X_pow
      _ = _ := by simp only [Polynomial.C_mul', map_sum, map_smul, smul_eq_mul, hΛ]
  have he : (∑ i, Λ (h i) P) = (Fintype.card ι : ℂ) * Λ f P := by
    simp only [calcΛ]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hk' : k+1 ≤ P.natDegree+1 := mem_range.mp hk
    rw [← mul_sum, havg _ hk', mul_left_comm]
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    (Fintype.card ι : ℝ) * ‖Λ f P‖ = ‖∑ i, Λ (h i) P‖ := by
      rw [he,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ i, ‖Λ (h i) P‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C := sum_le_sum fun i _ => hb (v i) (hlen i) (hv i) (h i) (hm i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Frontier

#print axioms Frontier.radial_preserve
