import RadialCircle
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Positivity

namespace Frontier
open Polynomial

/-!
# Taking the polynomial part at infinity

After division by X^D, the D discarded terms are individually controlled
outside the reference circle by Cauchy's coefficient estimate. This gives
a bound for the polynomial part on the circle and at specified exterior
points. The closed disk follows by the maximum modulus principle.
-/

/-- Each of the low-order terms satisfies the normalized bound outside the circle. -/
private theorem radial_low_term (P : ℂ[X]) (D : ℕ) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hc : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M * ‖z‖^D)
    (z : ℂ) (hz : R ≤ ‖z‖) (k : ℕ) (hk : k ≤ D) :
    ‖P.coeff k * z^k‖ ≤ M * ‖z‖^D := by
  have hcoef : ‖P.coeff k‖ ≤ M * R^(D-k) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hR k)).mp
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    apply radial_circle_coeff P hR (mul_nonneg hM (pow_pos hR D).le) _ k
    intro w hw
    exact (hc w hw).trans_eq (by rw [hw])
  rw [norm_mul, norm_pow]
  calc
    _ ≤ M * ‖z‖^(D-k) * ‖z‖^k :=
      mul_le_mul_of_nonneg_right
        (hcoef.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hz _) hM))
        (pow_nonneg (norm_nonneg z) k)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

/-- Estimate for the remainder of the Euclidean division by X^D. -/
theorem radial_remainder (P : ℂ[X]) (D : ℕ) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hc : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M * ‖z‖^D)
    (z : ℂ) (hz : R ≤ ‖z‖) :
    ‖(P %ₘ X^D).eval z‖ ≤ (D : ℝ) * (M * ‖z‖^D) := by
  let T := P %ₘ X^D
  have ht : T.degree < ↑D := by
    simpa only [degree_X_pow] using degree_modByMonic_lt P (monic_X_pow D)
  have hc' (i : Fin D) : T.coeff i.val = P.coeff i.val := by
    have he := congrArg (fun Q : ℂ[X] => Q.coeff i.val) (modByMonic_add_div P (X^D))
    change (T + X^D * (P /ₘ X^D)).coeff i.val = _ at he
    rw [coeff_add, coeff_X_pow_mul', if_neg (not_le.mpr i.isLt), add_zero] at he
    exact he
  change ‖T.eval z‖ ≤ _
  rw [eval_eq_sum, ← sum_fin (fun j c => c * z^j) (fun _ => zero_mul _) ht]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (Finset.univ : Finset (Fin D)).card • (M * ‖z‖^D) := by
      apply Finset.sum_le_card_nsmul
      intro i _
      rw [hc' i]
      exact radial_low_term P D R M hR hM hc z hz i.val i.isLt.le
    _ = _ := by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A pointwise estimate for the polynomial part of P/X^D. -/
theorem radial_quotient (P : ℂ[X]) (D : ℕ) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hc : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M * ‖z‖^D)
    (z : ℂ) (hz : R ≤ ‖z‖) (hp : ‖P.eval z‖ ≤ M * ‖z‖^D) :
    ‖(P /ₘ X^D).eval z‖ ≤ (D+1 : ℝ) * M := by
  have div : z^D * (P /ₘ X^D).eval z = P.eval z - (P %ₘ X^D).eval z := by
    rw [eq_sub_iff_add_eq, add_comm, ← eval_X_pow (x := z) D, ← eval_mul, ← eval_add, modByMonic_add_div]
  apply (mul_le_mul_iff_right₀ (pow_pos (hR.trans_le hz) D)).mp
  calc
    _ = ‖P.eval z - (P %ₘ X^D).eval z‖ := by rw [← norm_pow, ← norm_mul, div]
    _ ≤ ‖P.eval z‖ + ‖(P %ₘ X^D).eval z‖ := norm_sub_le _ _
    _ ≤ M * ‖z‖^D + (D : ℝ) * (M * ‖z‖^D) :=
      add_le_add hp (radial_remainder P D R M hR hM hc z hz)
    _ = _ := by rw [add_mul, one_mul, mul_add]; ac_rfl

/-- Truncation with the degree and the leading coefficient retained. -/
theorem radial_truncate (P : ℂ[X]) (n D : ℕ) (hP : P.Monic)
    (hdeg : P.natDegree = n + D) (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (E : Set ℂ) (hc : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M * ‖z‖^D)
    (he : ∀ z ∈ E, R ≤ ‖z‖ → ‖P.eval z‖ ≤ M * ‖z‖^D) :
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧ ∀ z ∈ E, ‖Q.eval z‖ ≤ (D+1 : ℝ) * M := by
  refine ⟨P /ₘ X^D, ?_, ?_, ?_⟩
  · have hd : degree (X^D : ℂ[X]) ≤ P.degree := by
      rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, hdeg]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_left D n)
    exact (leadingCoeff_divByMonic_of_monic (monic_X_pow D) hd).trans hP
  · rw [natDegree_divByMonic P (monic_X_pow D), natDegree_X_pow, hdeg, Nat.add_sub_cancel]
  · intro z hz
    rcases le_total R ‖z‖ with h|h
    · exact radial_quotient P D R M hR hM hc z h (he z hz h)
    · refine radial_circle_inside _ hR (mul_nonneg (by positivity) hM) ?_ z h
      intro w hw
      exact radial_quotient P D R M hR hM hc w hw.ge (hc w hw)

end Frontier

#print axioms Frontier.radial_remainder
#print axioms Frontier.radial_quotient
#print axioms Frontier.radial_truncate
