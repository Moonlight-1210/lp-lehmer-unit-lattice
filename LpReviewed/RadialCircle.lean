import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Reverse

namespace Frontier
open Polynomial Metric

/-!
# Three consequences of an upper bound on a circle

Inside the disk use the maximum modulus principle. Outside it, reflect
the polynomial in a prescribed degree and use the disk statement on the
inverted circle. The coefficient estimate follows from Cauchy's theorem.
-/

/-- A circle bound for a polynomial also holds in the closed disk. -/
theorem radial_circle_inside (P : ℂ[X]) {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖P.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := R)) P.differentiable.diffContOnCl ?_ ?_
  · intro w hw
    apply h w
    simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hw
  · simpa only [closure_ball _ hR.ne', mem_closedBall, dist_zero_right] using hz

private theorem radial_reflect_eval_norm (P : ℂ[X]) (n : ℕ) (hn : P.natDegree ≤ n)
    (z : ℂ) (hz : 0 < ‖z‖) :
    ‖(reflect n P).eval z⁻¹‖ * ‖z‖ ^ n = ‖P.eval z‖ := by
  let : Invertible z := invertibleOfNonzero (norm_pos_iff.mp hz)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z n P hn
  rw [invOf_eq_inv, eval₂_id, eval₂_id] at he
  rw [← norm_pow, ← norm_mul, he]

/-- Growth outside a circle with any degree upper bound. -/
theorem radial_circle_outside (P : ℂ[X]) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M)
    (n : ℕ) (hn : P.natDegree ≤ n) (z : ℂ) (hz : R ≤ ‖z‖) :
    ‖P.eval z‖ ≤ M * (‖z‖ / R)^n := by
  have hrev (w : ℂ) (hw : ‖w‖ = R⁻¹) : ‖(reflect n P).eval w‖ ≤ M / R^n := by
    have he : ‖w⁻¹‖ = R := by rw [norm_inv, hw, inv_inv]
    have hq := radial_reflect_eval_norm P n hn w⁻¹ (he.symm ▸ hR)
    rw [inv_inv, he] at hq
    exact (le_div_iff₀ (pow_pos hR n)).mpr (hq.trans_le (h w⁻¹ he))
  have hz' := hR.trans_le hz
  have hi : ‖z⁻¹‖ ≤ R⁻¹ := by rw [norm_inv]; exact (inv_le_inv₀ hz' hR).mpr hz
  have hb := radial_circle_inside (reflect n P) (inv_pos.mpr hR)
    (div_nonneg hM (pow_pos hR n).le) hrev z⁻¹ hi
  calc
    _ = ‖(reflect n P).eval z⁻¹‖ * ‖z‖ ^ n :=
      (radial_reflect_eval_norm P n hn z hz').symm
    _ ≤ M / R^n * ‖z‖ ^ n := mul_le_mul_of_nonneg_right hb (pow_pos hz' n).le
    _ = _ := by rw [div_mul_eq_mul_div, mul_div_assoc, div_pow]

/-- Exact-degree form, with nonnegativity of the bound automatic. -/
theorem radial_exterior (F : Polynomial ℂ) (N : ℕ) (hN : F.natDegree = N)
    (R B : ℝ) (hR : 0 < R) (h : ∀ w : ℂ, ‖w‖ = R → ‖F.eval w‖ ≤ B)
    (z : ℂ) (hz : R ≤ ‖z‖) : ‖F.eval z‖ ≤ B * (‖z‖ / R)^N :=
  radial_circle_outside F hR
    ((norm_nonneg _).trans (h R (Complex.norm_of_nonneg hR.le))) h N hN.le z hz

private theorem radial_iterated_poly (P : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => P.eval x) = fun x => (derivative^[k] P).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- Cauchy's estimate for the coefficients, including indices above the degree. -/
theorem radial_circle_coeff (P : ℂ[X]) {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖P.eval z‖ ≤ M) (k : ℕ) :
    ‖P.coeff k‖ * R^k ≤ M := by
  have hs (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖P.eval z‖ ≤ M :=
    h z (by simpa only [mem_sphere, dist_zero_right] using hz)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k hR P.differentiable.diffContOnCl hs
  rw [radial_iterated_poly] at hc
  change ‖(derivative^[k] P).eval 0‖ ≤ _ at hc
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
    le_div_iff₀ (pow_pos hR k), mul_assoc] at hc
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.factorial_pos k) :
    (0 : ℝ) < k.factorial)).mp hc

end Frontier

#print axioms Frontier.radial_circle_inside
#print axioms Frontier.radial_circle_coeff
#print axioms Frontier.radial_circle_outside
#print axioms Frontier.radial_exterior
