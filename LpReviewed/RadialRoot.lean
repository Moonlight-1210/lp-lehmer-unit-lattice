import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

open PowerSeries
namespace Frontier

/-- The integral Catalan series, specialized at -V, supplies a square
root with no division by 2 in the power series ring. -/
theorem radial_sqrt_one_four (V : PowerSeries ℤ) (hv : constantCoeff V = 0) :
    ∃ f : PowerSeries ℤ, constantCoeff f = 1 ∧ f^2 = 1 + 4*V := by
  have hs : HasSubst (-V) := HasSubst.of_constantCoeff_zero' (by rw [map_neg,hv,neg_zero])
  let g : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hs
  let h := PowerSeries.map (Nat.castRingHom ℤ)
  let U : PowerSeries ℤ := g (h catalanSeries)
  have hx : g X = -V := by
    unfold g
    rw [coe_substAlgHom, subst_X hs]
  have hc : U^2 * (-V) + 1 = U := by
    have eq := congrArg g (congrArg h catalanSeries_sq_mul_X_add_one)
    rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X,
      map_add, map_mul, map_pow, map_one, hx] at eq
    exact eq
  refine ⟨1 + 2*V*U, ?_, ?_⟩
  · simp [hv]
  · calc
      _ = 1 + 4*V + 4*V*(U-(U^2 * (-V) + 1)) := by ring
      _ = _ := by rw [hc,sub_self,mul_zero,add_zero]

/-- Integral square-root lemma for the product of two normalized series
which agree modulo four. -/
theorem radial_sqrt_series (A B : PowerSeries ℤ)
    (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (h : (4 : PowerSeries ℤ) ∣ B - A) :
    ∃ f : PowerSeries ℤ, constantCoeff f = 1 ∧ f^2 = A*B := by
  obtain ⟨W, hw⟩ := h
  have hua : IsUnit A := isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)
  obtain ⟨V,hv⟩ := (show A ∣ W from hua.dvd)
  rw [hv] at hw
  have ht := congrArg constantCoeff hw
  simp only [map_sub,hb,ha,sub_self,map_mul,one_mul,map_ofNat] at ht
  have h0 : constantCoeff V = 0 := by omega
  obtain ⟨y,hy,hy'⟩ := radial_sqrt_one_four V h0
  refine ⟨A*y, by rw [map_mul,ha,hy,one_mul], ?_⟩
  rw [mul_pow,hy',sub_eq_iff_eq_add.mp hw]
  ring

/-- Coefficient-ring version for the normalized polynomials giving the
two layers of branch points. -/
theorem radial_sqrt_polynomial (A B : Polynomial ℤ)
    (ha : A.coeff 0 = 1) (hb : B.coeff 0 = 1)
    (h : (4 : Polynomial ℤ) ∣ B - A) :
    ∃ f : PowerSeries ℤ, constantCoeff f = 1 ∧ f^2 = ((A*B : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [Polynomial.coe_mul]
  apply radial_sqrt_series
  · rwa [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  · rwa [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  · have hd := map_dvd (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) h
    rw [map_sub, map_ofNat] at hd
    exact hd

end Frontier

#print axioms Frontier.radial_sqrt_one_four
#print axioms Frontier.radial_sqrt_series
#print axioms Frontier.radial_sqrt_polynomial
