import RadialPairUnit
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The rank-one comparison in the logarithmic unit lattice

We use one coordinate per infinite place. At a complex place the local
multiplicity is inside the square in the lattice length, but outside it
when summing over all embeddings. The comparison is uniform in signature.
-/

namespace Frontier
open NumberField Module Finset

variable {K : Type} [Field K] [NumberField K]

/-- Regroup a sum over complex embeddings by the underlying infinite places. -/
theorem radial_arch_places (a : K) (g : ℝ → ℝ) :
    (∑ σ : K →ₐ[ℚ] ℂ, g ‖σ a‖) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * g (v a) := by
  classical
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => g ‖φ a‖)
    (fun σ => g ‖σ a‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← sum_fiberwise univ InfinitePlace.mk (fun φ => g ‖φ a‖)]
  refine sum_congr rfl fun v _ => ?_
  have h (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = v} : Finset _)) :
      g ‖φ a‖ = g (v a) := by rw [← (mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [sum_congr rfl h, sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

omit [NumberField K] in
private theorem bertrand_mult_le (v : InfinitePlace K) : (v.mult : ℝ) ≤ 2 := by
  rw [InfinitePlace.mult]
  split <;> norm_num

/-- The two scaled squared lengths differ by at most a factor of two. -/
theorem radial_bertrand_compare (a : K) :
    (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2 ≤
      2 * (Fintype.card (InfinitePlace K) : ℝ) *
        ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v a))^2 ∧
    (Fintype.card (InfinitePlace K) : ℝ) *
        ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v a))^2 ≤
      2 * (finrank ℚ K : ℝ) * ∑ σ : K →ₐ[ℚ] ℂ, (Real.log ‖σ a‖)^2 := by
  have hd : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hs : (Fintype.card (InfinitePlace K) : ℝ) ≤ finrank ℚ K := by
    rw [← hd]
    simpa using (sum_le_sum (s := univ) (fun (v : InfinitePlace K) _ =>
      (InfinitePlace.one_le_mult (w := v))))
  have ht : (finrank ℚ K : ℝ) ≤ 2 * Fintype.card (InfinitePlace K) := by
    rw [← hd, mul_comm]
    simpa [nsmul_eq_mul] using (sum_le_sum (s := univ) (fun v _ =>
      bertrand_mult_le (K := K) v))
  rw [radial_arch_places a (fun x => (Real.log x)^2)]
  constructor
  · refine mul_le_mul ht (sum_le_sum fun v _ => ?_) ?_ (by positivity)
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ InfinitePlace.one_le_mult (by decide))
        (sq_nonneg _)
    · exact sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · rw [mul_comm (2:ℝ), mul_assoc]
    refine mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_pow, ← mul_assoc, sq (v.mult : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bertrand_mult_le v) (Nat.cast_nonneg _)) (sq_nonneg _)

/-- Bertrand's rank-one inequality with an explicit absolute constant. -/
theorem radial_bertrand (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    1/(3+Real.sqrt 2)^2 < (Fintype.card (InfinitePlace K) : ℝ) *
      ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v a))^2 := by
  have h := (radial_pair_unit a ha hi hz ht).trans_le (radial_bertrand_compare a).1
  rw [show (2:ℝ)/(3+Real.sqrt 2)^2 = 2*(1/(3+Real.sqrt 2)^2) by ring, mul_assoc] at h
  exact lt_of_mul_lt_mul_left h (by norm_num : (0 : ℝ) ≤ 2)

end Frontier

#print axioms Frontier.radial_arch_places
#print axioms Frontier.radial_bertrand_compare
#print axioms Frontier.radial_bertrand
