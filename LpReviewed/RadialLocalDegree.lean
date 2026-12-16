import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Local multiplicities at finite places

The local degree is the ramification index times the residue degree.
For any prime below a given place, the sum of these local degrees over
the primes above it is the rank of the ring of integers.
-/

namespace Frontier
open NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Local weight used to undo the prime-ideal normalization of a finite place. -/
noncomputable def radialLocalDegree (v : FinitePlace K) : ℝ :=
  ((v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ : ℕ) : ℝ)

/-- The local degree is positive. -/
theorem radial_local_pos (v : FinitePlace K) : 0 < radialLocalDegree v := by
  unfold radialLocalDegree
  apply Nat.cast_pos.mpr
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

/-- A single local degree cannot exceed the absolute field degree. -/
theorem radial_local_le (v : FinitePlace K) :
    radialLocalDegree v ≤ Module.finrank ℚ K := by
  let q := v.maximalIdeal.asIdeal
  let p := q.under ℤ
  let w : p.primesOver (𝓞 K) := ⟨q, v.maximalIdeal.isPrime, ⟨rfl⟩⟩
  have ht := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  rw [RingOfIntegers.rank] at ht
  unfold radialLocalDegree
  apply Nat.cast_le.mpr
  rw [← ht]
  exact Finset.single_le_sum
    (f := fun i : p.primesOver (𝓞 K) => i.1.ramificationIdx ℤ * i.1.inertiaDeg ℤ)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ w)

end Frontier

#print axioms Frontier.radial_local_pos
#print axioms Frontier.radial_local_le
