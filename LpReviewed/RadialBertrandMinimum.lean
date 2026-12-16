import RadialBertrand
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! The infimum of the Euclidean lengths of the nonzero vectors of
the full logarithmic unit lattice, with all infinite places retained. -/

namespace Frontier
open NumberField Finset
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Full weighted logarithmic vector, without deleting a coordinate. -/
noncomputable def bertrandVector (u : (𝓞 K)ˣ) (v : InfinitePlace K) : ℝ :=
  (v.mult : ℝ) * Real.log (v (u : K))

/-- The length spectrum of the nonzero logarithmic vectors of units. -/
noncomputable def bertrandLengths (K : Type) [Field K] [NumberField K] : Set ℝ :=
  {r | ∃ u : (𝓞 K)ˣ, bertrandVector u ≠ 0 ∧
    r = Real.sqrt (∑ v : InfinitePlace K, (bertrandVector u v)^2)}

theorem bertrand_vector_zero_iff (u : (𝓞 K)ˣ) :
    bertrandVector u = 0 ↔ u ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.mem_torsion K, funext_iff]
  exact forall_congr' fun _ => NumberField.Units.dirichletUnitTheorem.mult_log_place_eq_zero

/-- A fundamental unit supplies a nonzero vector in every positive rank. -/
theorem bertrand_lengths_nonempty (h : 2 ≤ Fintype.card (InfinitePlace K)) :
    (bertrandLengths K).Nonempty := by
  let i : Fin (NumberField.Units.rank K) := ⟨0, by unfold NumberField.Units.rank; omega⟩
  let u := NumberField.Units.fundSystem K i
  refine ⟨_,u,?_,rfl⟩
  intro hz
  have he := NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr
    ((bertrand_vector_zero_iff u).mp hz)
  unfold u at he
  rw [NumberField.Units.logEmbedding_fundSystem] at he
  exact (NumberField.Units.basisUnitLattice K).ne_zero i (Subtype.ext he)

/-- Euclidean length of each nonzero logarithmic vector. -/
theorem bertrand_length_gt (u : (𝓞 K)ˣ) (hu : bertrandVector u ≠ 0) :
    1 / ((3 + Real.sqrt 2) * Real.sqrt (Fintype.card (InfinitePlace K))) <
      Real.sqrt (∑ v : InfinitePlace K, (bertrandVector u v)^2) := by
  have hi : IsIntegral ℤ (u : K)⁻¹ := by
    have hh : ((u⁻¹ : (𝓞 K)ˣ) : K) = (u : K)⁻¹ := by
      simp
    rw [← hh]
    exact RingOfIntegers.isIntegral_coe (↑(u⁻¹) : 𝓞 K)
  have ht (n : ℕ) (hn : 0 < n) (he : (u : K)^n = 1) : False := by
    apply hu
    rw [bertrand_vector_zero_iff, NumberField.Units.torsion, CommGroup.mem_torsion,
      isOfFinOrder_iff_pow_eq_one]
    refine ⟨n,hn,NumberField.Units.coe_injective K ?_⟩
    dsimp only
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one, he]
  have hb := radial_bertrand (u : K) (RingOfIntegers.isIntegral_coe (u : 𝓞 K))
    hi (NumberField.Units.coe_ne_zero u) ht
  have hcard : 0 < (Fintype.card (InfinitePlace K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.sqrt_lt_sqrt (by positivity) hb
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity),
    Real.sqrt_mul hcard.le] at hs
  rw [← div_div, div_lt_iff₀ (Real.sqrt_pos.mpr hcard)]
  rw [mul_comm]
  exact hs

/-- The first minimum in the full Euclidean logarithmic unit lattice. -/
theorem radial_bertrand_minimum (h : 2 ≤ Fintype.card (InfinitePlace K)) :
    1 / ((3 + Real.sqrt 2) * Real.sqrt (Fintype.card (InfinitePlace K))) ≤
      sInf (bertrandLengths K) := by
  refine le_csInf (bertrand_lengths_nonempty h) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (bertrand_length_gt u hu).le

end Frontier

#print axioms Frontier.bertrand_vector_zero_iff
#print axioms Frontier.bertrand_lengths_nonempty
#print axioms Frontier.bertrand_length_gt
#print axioms Frontier.radial_bertrand_minimum
