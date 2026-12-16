import RadialFinite
import RadialWeighted

/-!
# A uniform weighted form of the Lp Lehmer bound

Use all complex embeddings, once each, and normalized finite places.
The native finite place value incorporates the local degree in its
exponent. The function radialLp divides its logarithm by w v and uses
w v as the weight. The assertions work for every 0 < w v ≤ [K:ℚ].
-/

namespace Frontier
open NumberField Module
variable {K : Type} [Field K] [NumberField K]

theorem radial_lehmer_lp (a : K) (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1)
    (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v) (hd : ∀ v, w v ≤ finrank ℚ K)
    (p : ℝ) (hp : 2 ≤ p) : Real.sqrt (1/10) ≤ radialLp a w p := by
  by_cases h : IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹
  · exact radialLp_of_unit a h.1 h.2 hz ht w hw p hp
  obtain ⟨v,hv⟩ := radial_finite_gap a hz h
  exact radial_log_two.trans (hv.trans
    (radialLp_of_large_place a hz w hw hd p (by linarith) v))

/-- At least one logarithmic absolute value witnesses the endpoint. -/
theorem radial_lehmer_infty (a : K) (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1)
    (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v) (hd : ∀ v, w v ≤ finrank ℚ K) :
    (∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ)*|Real.log ‖σ a‖|) ∨
    (∃ v : FinitePlace K, Real.sqrt (1/10) ≤
      (finrank ℚ K : ℝ) * (|Real.log (v a)| / w v)) := by
  by_cases h : IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹
  · exact Or.inl (radial_unit_infty a h.1 h.2 hz ht)
  obtain ⟨v,hv⟩ := radial_finite_gap a hz h
  right
  refine ⟨v, radial_log_two.trans (hv.trans ?_)⟩
  calc
    _ = w v * (|Real.log (v a)| / w v) := by rw [mul_comm, div_mul_cancel₀ _ (hw v).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd v) (div_nonneg (abs_nonneg _) (hw v).le)

end Frontier

#print axioms Frontier.radial_lehmer_lp
#print axioms Frontier.radial_lehmer_infty
