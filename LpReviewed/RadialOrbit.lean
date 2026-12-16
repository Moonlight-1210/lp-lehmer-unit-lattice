import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Frontier
open Polynomial NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-!
# Integral orbit polynomial and logarithmic conditions

The reverse characteristic polynomial comes from multiplication by the
algebraic integer on an integral basis. Evaluating at all integers and
using the norm formula proves the factorization, with multiplicities.
No primitive-element hypothesis or simplicity assumption is needed.
-/

private theorem radial_orbit_norm (x : 𝓞 K) :
    ((Algebra.norm ℤ x : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (x : K) := by
  rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast]

private theorem radial_charpoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (r : ℤ) :
    eval r M.charpolyRev = (1 - r • M).det := by
  rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  change eval r ((1 - (X : ℤ[X]) • M.map C) i j) = _
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
  rcases eq_or_ne i j with hij | hij <;> simp [Matrix.one_apply, hij, smul_eq_mul]

/-- The reverse characteristic polynomial of multiplication by an algebraic
integer factors over all complex embeddings, even for a non-generator. -/
theorem radial_orbit_polynomial (a : K) (ha : IsIntegral ℤ a) :
    ∃ P : ℤ[X], P.coeff 0 = 1 ∧
      P.map (Int.castRingHom ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, (1 - C (σ a) * X) := by
  classical
  let x : 𝓞 K := ⟨a,ha⟩
  let b := RingOfIntegers.basis K
  let M := Algebra.leftMulMatrix b x
  refine ⟨M.charpolyRev, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨r,rfl⟩
  change eval _ _ = eval _ _
  have he : (1 - r • M).det = Algebra.norm ℤ (1 - r • x) := by
    rw [Algebra.norm_eq_matrix_det b, _root_.map_sub, _root_.map_one,
      map_zsmul]
  rw [eval_map_apply, radial_charpoly_eval, he, eval_prod]
  refine (radial_orbit_norm (1 - r • x)).trans ?_
  refine Finset.prod_congr rfl fun σ _ => ?_
  change σ (algebraMap (𝓞 K) K (1 - r • x)) = _
  rw [_root_.map_sub, _root_.map_one, map_zsmul, _root_.map_sub, _root_.map_one, map_zsmul]
  change 1 - r • σ a = _
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, zsmul_eq_mul, mul_comm]
  rfl

/-- The complex logarithms sum to zero for a unit. -/
theorem radial_orbit_sum (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹)
    (h0 : a ≠ 0) : ∑ σ : K →ₐ[ℚ] ℂ, Real.log ‖σ a‖ = 0 := by
  let x : 𝓞 K := ⟨a,ha⟩
  let y : 𝓞 K := ⟨a⁻¹,hi⟩
  have hu : IsUnit x := IsUnit.of_mul_eq_one y (by
    apply RingOfIntegers.ext
    exact mul_inv_cancel₀ h0)
  have hn : IsUnit (Algebra.norm ℤ x) := hu.map _
  have he : ‖∏ σ : K →ₐ[ℚ] ℂ, σ a‖ = 1 := by
    change ‖∏ σ : K →ₐ[ℚ] ℂ, σ (x : K)‖ = 1
    rw [← radial_orbit_norm]
    rcases Int.isUnit_iff.mp hn with h|h <;> rw [h] <;> simp
  rw [← Real.log_prod, ← norm_prod, he, Real.log_one]
  exact fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr h0)

/-- Kronecker's theorem supplies a conjugate with nonzero logarithm. -/
theorem radial_orbit_exists (a : K) (ha : IsIntegral ℤ a) (h0 : a ≠ 0)
    (hnot : ∀ m : ℕ, 0 < m → a^m ≠ 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, Real.log ‖σ a‖ ≠ 0 := by
  by_contra h
  have hall (φ : K →+* ℂ) : ‖φ a‖ ≤ 1 := by
    by_contra! hbig
    exact h ⟨φ.toRatAlgHom, (Real.log_pos hbig).ne'⟩
  obtain ⟨m,hm,he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ h0 ha hall
  exact hnot m hm he

end Frontier

#print axioms Frontier.radial_orbit_polynomial
#print axioms Frontier.radial_orbit_sum
#print axioms Frontier.radial_orbit_exists
