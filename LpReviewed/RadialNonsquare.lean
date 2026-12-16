import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Frontier
open Polynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A collision-free layer cannot be covered by the twice-powered layer
unless all logarithmic moduli vanish. No Galois assumption is needed. -/
theorem radial_unmatched (z : ι → ℂ)
    (hinj : Function.Injective (fun i => (z i)^2))
    (ht : ∃ i, Real.log ‖z i‖ ≠ 0) :
    ∃ i, ∀ j, (z i)^2 ≠ (z j)^4 := by
  classical
  by_contra! h
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i j he
    apply hinj
    change z i ^ 2 = z j ^ 2
    rw [hf i, hf j, he]
  let e : ι ≃ ι := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
  let g (i : ι) := (Real.log ‖z i‖)^2
  have scale (i : ι) : g i = 4 * g (e i) := by
    have hg := congrArg (fun x : ℂ => Real.log ‖x‖) (hf i)
    simp only [norm_pow, Real.log_pow, Nat.cast_ofNat] at hg
    have hh : Real.log ‖z i‖ = 2 * Real.log ‖z (e i)‖ := by
      change Real.log ‖z i‖ = 2 * Real.log ‖z (f i)‖
      linarith
    unfold g
    rw [hh]
    ring
  have hs : ∑ i, g i = 4 * ∑ i, g i := by
    calc
      _ = ∑ i, 4 * g (e i) := sum_congr rfl fun i _ => scale i
      _ = _ := by rw [← mul_sum, e.sum_comp g]
  obtain ⟨i,hi⟩ := ht
  have hz : ∑ i, g i = 0 := by linarith
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := g)
    fun j _ => sq_nonneg _).mp hz i (mem_univ i)
  exact (pow_ne_zero 2 hi) hh

private theorem radial_factor_eval {a b : ℂ} (hb : b ≠ 0) (hne : b ≠ a) :
    Polynomial.eval b⁻¹ (1 - C a * X) ≠ 0 := by
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  exact sub_ne_zero.mpr (fun h => hne ((mul_inv_eq_one₀ hb).mp h.symm).symm)

/-- A simple zero of the product of the two reciprocal power layers. -/
theorem radial_simple_zero (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (hinj : Function.Injective (fun i => (z i)^2))
    (ht : ∃ i, Real.log ‖z i‖ ≠ 0) :
    ∃ w : ℂ, rootMultiplicity w
      ((∏ i, (1 - C (z i ^ 2) * X)) * (∏ i, (1 - C (z i ^ 4) * X))) = 1 := by
  classical
  obtain ⟨i,hi⟩ := radial_unmatched z hinj ht
  let u := z i ^ 2
  have hu : u ≠ 0 := pow_ne_zero _ (hz i)
  let p (j : ι) : Polynomial ℂ := 1 - C (z j ^ 2) * X
  let q (j : ι) : Polynomial ℂ := 1 - C (z j ^ 4) * X
  let T := (∏ j ∈ univ.erase i, p j) * (∏ j, q j) * C (-u)
  have hm : ¬ T.IsRoot u⁻¹ := by
    change T.eval u⁻¹ ≠ 0
    unfold T
    rw [eval_mul, eval_mul, eval_prod, eval_prod, eval_C]
    refine mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr ?_)
      (prod_ne_zero_iff.mpr ?_)) (neg_ne_zero.mpr hu)
    · intro j hj
      exact radial_factor_eval hu fun eq => (mem_erase.mp hj).1 (hinj eq.symm)
    · intro j _
      exact radial_factor_eval hu (hi j)
  have ht0 : T ≠ 0 := by
    intro he
    exact hm (by rw [he]; exact eval_zero)
  have hpi : p i = C (-u) * (X - C u⁻¹) := by
    have h1 : C u * C u⁻¹ = (1 : Polynomial ℂ) := by
      rw [← map_mul, mul_inv_cancel₀ hu, map_one]
    change 1 - C u * X = _
    rw [map_neg,mul_sub,neg_mul,neg_mul,h1]
    ring
  refine ⟨u⁻¹, ?_⟩
  change rootMultiplicity _ ((∏ j, p j) * (∏ j, q j)) = 1
  have eq : (∏ j, p j) * (∏ j, q j) = T * (X - C u⁻¹)^1 := by
    rw [← mul_prod_erase univ p (mem_univ i), hpi, pow_one]
    unfold T
    ring
  rw [eq, rootMultiplicity_mul_X_sub_C_pow ht0, rootMultiplicity_eq_zero hm, zero_add]

/-- A simple zero contradicts the even multiplicity forced by a rational
square root. The denominator may vanish at the selected simple zero. -/
theorem radial_nonsquare (P : Polynomial ℂ) (f : PowerSeries ℂ)
    (hf : f^2 = (P : PowerSeries ℂ)) (hs : ∃ w, rootMultiplicity w P = 1) :
    ¬ ∃ p q : Polynomial ℂ, q.coeff 0 = 1 ∧ (q : PowerSeries ℂ) * f = p := by
  rintro ⟨p,q,hq,he⟩
  obtain ⟨w,hw⟩ := hs
  have hq0 : q ≠ 0 := by
    intro eq
    simp [eq] at hq
  have hP0 : P ≠ 0 := ((rootMultiplicity_pos' (x := w) (p := P)).mp (by omega)).1
  have h : p * p = (q * q) * P := by
    apply Polynomial.coe_injective ℂ
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← he, ← hf]
    ring
  have h0 := mul_ne_zero (mul_ne_zero hq0 hq0) hP0
  have hp0 : p * p ≠ 0 := by rwa [h]
  have ha := congrArg (rootMultiplicity w) h
  rw [rootMultiplicity_mul hp0, rootMultiplicity_mul h0,
    rootMultiplicity_mul (mul_ne_zero hq0 hq0), hw] at ha
  omega

end
end Frontier

#print axioms Frontier.radial_unmatched
#print axioms Frontier.radial_simple_zero
#print axioms Frontier.radial_nonsquare
