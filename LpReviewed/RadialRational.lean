import RadialHankel
import Mathlib.RingTheory.PowerSeries.Trunc

namespace Frontier
open PowerSeries Finset
variable {K : Type*} [Field K]

private theorem radial_trunc (f : PowerSeries K) (n : ℕ)
    (h : ∀ m ≥ n, coeff m f = 0) :
    (trunc n f : PowerSeries K) = f := by
  apply PowerSeries.ext
  intro m
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact (h m (by omega)).symm

/-- The formal series form of the Hankel rationality criterion.
The polynomial denominator has constant coefficient one. -/
theorem radial_hankel_rational (a : ℕ → K)
    (h : ∃ N, ∀ n ≥ N, (radialHankel a n).det = 0) :
    ∃ p q : Polynomial K, q.coeff 0 = 1 ∧
      (q : PowerSeries K) * PowerSeries.mk a = (p : PowerSeries K) := by
  classical
  obtain ⟨n,c,hc⟩ := radial_hankel_recurrence a h
  let Q : PowerSeries K := 1 - ∑ i : Fin n, C (c i) * X ^ (n - i.val)
  have hzero : coeff 0 Q = 1 := by
    unfold Q
    rw [map_sub, map_sum, coeff_one, if_pos rfl]
    have hz (i : Fin n) : coeff 0 (C (c i) * X ^ (n - i.val)) = 0 := by
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    simp only [hz, sum_const_zero, sub_zero]
  have hQ : (trunc (n+1) Q : PowerSeries K) = Q := by
    apply radial_trunc
    intro m hm
    unfold Q
    rw [map_sub, map_sum, coeff_one, if_neg (by omega)]
    have hz (i : Fin n) : coeff m (C (c i) * X ^ (n - i.val)) = 0 := by
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    simp only [hz, sum_const_zero, sub_zero]
  have hP : (trunc n (Q * PowerSeries.mk a) : PowerSeries K) = Q * PowerSeries.mk a := by
    apply radial_trunc
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm n j]
    unfold Q
    rw [sub_mul, one_mul, sum_mul, map_sub, map_sum, coeff_mk, sub_eq_zero, hc]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_mk,
      show j+n-(n-i.val) = j+i.val by omega, mul_comm]
  refine ⟨trunc n (Q * PowerSeries.mk a), trunc (n+1) Q, ?_, ?_⟩
  · rw [← Polynomial.coeff_coe, hQ, hzero]
  · rw [hQ, hP]

end Frontier

#print axioms Frontier.radial_hankel_rational
