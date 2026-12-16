import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Frontier
open PowerSeries Finset
open scoped ComplexConjugate
noncomputable section

/-!
# Exact discrete moments for the reciprocal square root

The generating series is characterized by its formal derivative. Every
finite truncation of the corresponding moment sequence is represented
exactly by averaging at real points of the unit interval.
-/

def radialArc : PowerSeries ℂ :=
  PowerSeries.mk fun n => (Nat.centralBinom n : ℂ) / 4^n

theorem radial_arc_coeff (k : ℕ) :
    coeff k radialArc = (Nat.centralBinom k : ℂ) / 4^k := coeff_mk _ _

theorem radial_arc_constant : constantCoeff radialArc = 1 := by
  simp [radialArc, constantCoeff_mk]

private theorem radial_arc_deriv_coeff (n : ℕ) :
    2 * coeff n (derivative ℂ radialArc) =
      (2 * (n : ℂ) + 1) * coeff n radialArc := by
  have hc : ((n : ℂ) + 1) * ((n + 1).centralBinom : ℂ) =
      2 * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [coeff_derivative, radial_arc_coeff, radial_arc_coeff, pow_succ]
  field_simp
  linear_combination 2 * hc

private theorem radial_arc_deriv :
    2 * derivative ℂ radialArc * (1-X) = radialArc := by
  rw [mul_sub,mul_one,two_mul]
  apply PowerSeries.ext
  intro n
  have h := radial_arc_deriv_coeff n
  cases n with
  | zero =>
    rw [map_sub, map_add, coeff_zero_eq_constantCoeff_apply (_ * X),
      map_mul, constantCoeff_X, mul_zero, sub_zero, ← two_mul, h]
    simp
  | succ n =>
    rw [map_sub, map_add, coeff_succ_mul_X, map_add, ← two_mul, ← two_mul, h,
      coeff_derivative, Nat.cast_succ]
    ring

theorem radial_arc_square : radialArc^2 * (1-X) = 1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_one,
      derivative_X, derivative_pow, Nat.cast_ofNat,
      show 2-1 = (1 : ℕ) from rfl, pow_one]
    calc
      _ = radialArc * (2 * derivative ℂ radialArc * (1-X) - radialArc) := by ring
      _ = 0 := by rw [radial_arc_deriv, sub_self, mul_zero]
  · rw [map_mul, map_pow, map_sub, map_one, constantCoeff_X, radial_arc_constant,
      sub_zero, one_pow, mul_one]

private theorem radial_arc_ortho {m : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ m)
    (k i : ℕ) (hk : k < m) (hi : i < m) (hne : i ≠ k) :
    ∑ j : Fin m, (ζ^i / ζ^k)^j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ^i / ζ^k)^j)]
  have h₁ : ζ^i / ζ^k ≠ 1 := by
    intro h
    exact hne (hz.pow_inj hi hk ((div_eq_one_iff_eq
      (pow_ne_zero _ (hz.ne_zero (by omega)))).mp h))
  have hg := geom_sum_mul (ζ^i / ζ^k) m
  rw [div_pow, pow_right_comm ζ i m, pow_right_comm ζ k m, hz.pow_eq_one, one_pow,
    one_pow, div_one, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h₁)

private theorem radial_arc_real {z : ℂ} (h : ‖z‖ = 1) :
    (((1 + z.re) / 2 : ℝ) : ℂ) = (z+1)^2 / (4*z) := by
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  have hc := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one] at hc
  have hs := Complex.add_conj z
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hs
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one,
    eq_div_iff (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) h0)]
  linear_combination hc - z * hs

private theorem radial_arc_expansion {m : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) (k j : ℕ) :
    (((1 + (ζ^j).re) / 2 : ℝ) : ℂ)^k =
      ∑ i ∈ range (2*k+1), (ζ^i / ζ^k)^j * (((2*k).choose i : ℂ) / 4^k) := by
  have hnorm : ‖ζ^j‖ = 1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm, one_pow]
  rw [radial_arc_real hnorm, div_pow, ← pow_mul, add_pow, mul_pow, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [one_pow, mul_one, div_pow, pow_right_comm ζ i j, pow_right_comm ζ k j]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A single discrete arcsine measure gives the first n moments, including
the zeroth moment. No limiting process is required. -/
theorem radial_arc_moment (n : ℕ) :
    ∃ t : Fin (2*n + 1) → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      ∀ k : ℕ, k ≤ n → (∑ j, (t j : ℂ)^k) = ((2*n+1 : ℕ) : ℂ) * coeff k radialArc := by
  let m := 2*n+1
  have hm : m ≠ 0 := by unfold m; omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm
  refine ⟨fun j => (1 + (ζ^j.val).re) / 2, ?_, ?_⟩
  · intro j
    have h := Complex.abs_re_le_norm (ζ^j.val)
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm,one_pow,abs_le] at h
    constructor <;> linarith
  · intro k hk
    simp only [radial_arc_expansion hz hm k]
    rw [sum_comm, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · rw [← sum_mul, div_self (pow_ne_zero _ (hz.ne_zero hm))]
      simp [radial_arc_coeff, Nat.centralBinom]
    · intro i hi hne
      have hki : i < 2*k+1 := mem_range.mp hi
      rw [← sum_mul, radial_arc_ortho hz k i (by unfold m; omega) (by unfold m; omega) hne,
        zero_mul]

/-- The nodes are independent of the scale b. The power-series identity
holds to every order even though only moments up to n are prescribed. -/
theorem radial_arc_scaled (n : ℕ) :
    ∃ t : Fin (2*n+1) → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      ∀ b : ℂ, ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧ g^2 * (1 - C b * X) = 1 ∧
        ∀ k : ℕ, k ≤ n → (∑ j, ((t j : ℂ) * b)^k) = ((2*n+1 : ℕ) : ℂ) * coeff k g := by
  obtain ⟨t,ht,hk⟩ := radial_arc_moment n
  refine ⟨t,ht,fun b => ⟨rescale b radialArc,?_,?_,?_⟩⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,
      coeff_zero_eq_constantCoeff_apply,radial_arc_constant,pow_zero,one_mul]
  · have h := congrArg (rescale b) radial_arc_square
    rwa [map_mul,map_pow,map_sub,map_one,rescale_X] at h
  · intro k hkn
    simp only [mul_pow,← sum_mul,hk k hkn,coeff_rescale]
    ring

end
end Frontier

#print axioms Frontier.radial_arc_coeff
#print axioms Frontier.radial_arc_constant
#print axioms Frontier.radial_arc_square
#print axioms Frontier.radial_arc_moment
#print axioms Frontier.radial_arc_scaled
