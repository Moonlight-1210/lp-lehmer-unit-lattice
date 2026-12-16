import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Frontier
open NumberField IsDedekindDomain
open scoped NumberField WithZero NNReal

variable {K : Type*} [Field K] [NumberField K]

/-!
# The finite-place gap for non-units

Mathlib's finite places are normalized by the norm of the corresponding
prime ideal. Thus every nontrivial discrete step in the logarithm has
absolute value at least log 2. The denominator ideal provides a place at
which a nonintegral element has a pole.
-/

/-- Only finitely many finite places contribute to a nonzero element's height. -/
theorem radial_finite_support (a : K) (hz : a ≠ 0) :
    {v : FinitePlace K | v a ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hz

/-- A nonintegral element lies outside some localization of the integer ring. -/
private theorem radial_valuation_pole (a : K) (ha : ¬ IsIntegral ℤ a) :
    ∃ v : HeightOneSpectrum (𝓞 K), 1 < v.valuation K a := by
  let I : Ideal (𝓞 K) := {
    carrier := {x | IsIntegral ℤ (algebraMap (𝓞 K) K x * a)}
    zero_mem' := by
      change IsIntegral ℤ (algebraMap (𝓞 K) K 0 * a)
      rw [map_zero, zero_mul]
      exact isIntegral_zero
    add_mem' := by
      intro x y hx hy
      change IsIntegral ℤ (algebraMap (𝓞 K) K (x+y) * a)
      rw [map_add, add_mul]
      exact IsIntegral.add hx hy
    smul_mem' := by
      intro r x hx
      change IsIntegral ℤ (algebraMap (𝓞 K) K (r*x) * a)
      rw [map_mul, mul_assoc]
      exact (RingOfIntegers.isIntegral_coe r).mul hx }
  have hI : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    change ¬ IsIntegral ℤ (algebraMap (𝓞 K) K 1 * a)
    rwa [map_one, one_mul]
  obtain ⟨𝔭, hm, hle⟩ := Ideal.exists_le_maximal I hI
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨𝔭, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩
  refine ⟨v, lt_of_not_ge ?_⟩
  intro h
  rw [← Valuation.mem_valuationSubring_iff,
      ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at h
  obtain ⟨b,s,hs,he⟩ := h
  have hne : algebraMap (𝓞 K) K s ≠ 0 := by
    apply IsFractionRing.to_map_eq_zero_iff.not.mpr
    exact fun e => (Ideal.mem_primeCompl_iff.mp hs) (e ▸ Ideal.zero_mem _)
  apply (Ideal.mem_primeCompl_iff.mp hs)
  apply hle
  change IsIntegral ℤ (algebraMap (𝓞 K) K s * a)
  rw [he, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  exact RingOfIntegers.isIntegral_coe b

/-- In the prime-ideal normalization a pole costs at least a factor two. -/
theorem radial_finite_pole (a : K) (ha : ¬ IsIntegral ℤ a) :
    ∃ v : FinitePlace K, 2 ≤ v a := by
  obtain ⟨v,hv⟩ := radial_valuation_pole a ha
  have hv0 := (zero_lt_one.trans hv).ne'
  have hlog := (WithZero.log_lt_log one_ne_zero hv0).mpr hv
  rw [WithZero.log_one] at hlog
  have he : WithZero.exp (1 : ℤ) ≤ v.valuation K a :=
    (WithZero.le_log_iff_exp_le hv0).mp (by omega)
  refine ⟨FinitePlace.mk v, ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_ofNat 2,
    NNReal.coe_le_coe]
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  refine le_trans ?_ ((WithZeroMulInt.toNNReal_strictMono hN).monotone he)
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change 2 ≤ (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (1 : ℤ)
  rw [zpow_one]
  have hN' : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact_mod_cast hN'

/-- An algebraic number outside the unit group has a logarithmic gap
at a finite place. The inequality uses the local norm normalization. -/
theorem radial_finite_gap (a : K) (_hz : a ≠ 0)
    (h : ¬ (IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹)) :
    ∃ v : FinitePlace K, Real.log 2 ≤ |Real.log (v a)| := by
  by_cases ha : IsIntegral ℤ a
  · obtain ⟨v,hv⟩ := radial_finite_pole a⁻¹ (fun hi => h ⟨ha,hi⟩)
    have he := Real.log_le_log (by norm_num) hv
    rw [map_inv₀, Real.log_inv] at he
    exact ⟨v, he.trans (neg_le_abs _)⟩
  · obtain ⟨v,hv⟩ := radial_finite_pole a ha
    exact ⟨v, (Real.log_le_log (by norm_num) hv).trans (le_abs_self _)⟩

end Frontier

#print axioms Frontier.radial_finite_support
#print axioms Frontier.radial_finite_pole
#print axioms Frontier.radial_finite_gap
