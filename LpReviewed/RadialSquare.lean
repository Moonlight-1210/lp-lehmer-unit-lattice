import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Frontier
open Polynomial

/-- The polynomial whose reciprocal roots are squared. It is defined
for arbitrary integer polynomials, including those with zero constant term. -/
noncomputable def radialSquare (P : ℤ[X]) : ℤ[X] :=
  contract 2 (P * P.comp (-X))

private theorem radial_comp_neg_coeff (P : ℤ[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : ℤ)^n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [add_comp, coeff_add, coeff_add, hP, hQ, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    have h : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
    rw [h, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst n; exact mul_comm _ _
    · simp

/-- The defining identity for the squaring transform holds over the integers. -/
theorem radial_square_expand (P : ℤ[X]) :
    expand ℤ 2 (radialSquare P) = P * P.comp (-X) := by
  let Q := P * P.comp (-X)
  have hQ : Q.comp (-X) = Q := by
    unfold Q
    rw [mul_comp, comp_neg_X_comp_neg_X, mul_comm]
  change expand ℤ 2 (contract 2 Q) = Q
  ext n
  rw [coeff_expand (by decide : 0 < 2), coeff_contract (by decide : 2 ≠ 0)]
  split_ifs with hd
  · rw [Nat.div_mul_cancel hd]
  · have ho : Odd n := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd)
    have hc := radial_comp_neg_coeff Q n
    rw [hQ, ho.neg_pow, one_pow, neg_one_mul] at hc
    omega

/-- The constant term transforms by squaring. -/
theorem radial_square_zero (P : ℤ[X]) :
    (radialSquare P).coeff 0 = (P.coeff 0)^2 := by
  unfold radialSquare
  rw [coeff_contract (by decide : 2 ≠ 0), zero_mul]
  simp [coeff_zero_eq_eval_zero, eval_comp, sq]

private abbrev radialModTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

private theorem radial_mod_two_comp (P : ℤ[X]) :
    (P.comp (-X)).map radialModTwo = P.map radialModTwo := by
  have h : (-X : (ZMod 2)[X]) = X := by
    ext n
    rw [coeff_neg, ZMod.neg_eq_self_mod_two]
  rw [map_comp, Polynomial.map_neg, map_X, h, comp_X]

private theorem radial_two_dvd_of_map (P : ℤ[X]) (h : P.map radialModTwo = 0) :
    (2 : ℤ[X]) ∣ P := by
  rw [← C_ofNat 2, C_dvd_iff_dvd_coeff]
  intro n
  have he := congrArg (fun Q : (ZMod 2)[X] => Q.coeff n) h
  change (P.map radialModTwo).coeff n = (0 : (ZMod 2)[X]).coeff n at he
  rw [coeff_map, coeff_zero] at he
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he

/-- Reduction of the actual polynomial transform is the identity modulo two. -/
theorem radial_square_two (P : ℤ[X]) : (2 : ℤ[X]) ∣ radialSquare P - P := by
  apply radial_two_dvd_of_map
  rw [Polynomial.map_sub, sub_eq_zero]
  apply expand_injective (by decide : 0 < 2)
  have hf : (frobenius (ZMod 2) 2).comp radialModTwo = radialModTwo := by
    ext
    simp
  rw [← map_expand, radial_square_expand, Polynomial.map_mul, radial_mod_two_comp,
    ← sq, ← map_frobenius_expand 2, ← map_expand, map_map, hf, map_expand]

/-- Squaring the reciprocal roots gains one further power of two. -/
theorem radial_square_lift {P Q : ℤ[X]} (h : (2 : ℤ[X]) ∣ Q - P) :
    (4 : ℤ[X]) ∣ radialSquare Q - radialSquare P := by
  obtain ⟨D,hD⟩ := h
  have hq : Q = P + 2 * D := by rw [← hD, add_sub_cancel]
  have hc : (2 : ℤ[X]) ∣ P * D.comp (-X) + D * P.comp (-X) := by
    apply radial_two_dvd_of_map
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, radial_mod_two_comp,
      radial_mod_two_comp, mul_comm (D.map radialModTwo)]
    ext n
    rw [coeff_add, coeff_zero, ← eq_neg_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
  obtain ⟨E,hE⟩ := hc
  have hex : (4 : ℤ[X]) ∣ expand ℤ 2 (radialSquare Q - radialSquare P) := by
    rw [_root_.map_sub, radial_square_expand, radial_square_expand, hq,
      add_comp, mul_comp, ofNat_comp]
    refine ⟨E + D * D.comp (-X), ?_⟩
    calc
      _ = 2 * (P * D.comp (-X) + D * P.comp (-X)) + 4 * D * D.comp (-X) := by ring
      _ = _ := by rw [hE]; ring
  rw [← C_ofNat 4, C_dvd_iff_dvd_coeff] at hex ⊢
  intro n
  simpa only [coeff_expand_mul (by decide : 0 < 2)] using hex (n*2)

/-- Integral polynomial congruence between the fourth and second powers. -/
theorem radial_square_four (P : ℤ[X]) :
    (4 : ℤ[X]) ∣ radialSquare (radialSquare P) - radialSquare P :=
  radial_square_lift (radial_square_two P)

/-- A form for independently defined polynomials satisfying the two
factorizations after substituting the square of the variable. -/
theorem radial_square_four_of_comp {P A B : ℤ[X]}
    (hA : A.comp (X^2) = P * P.comp (-X))
    (hB : B.comp (X^2) = A * A.comp (-X)) : (4 : ℤ[X]) ∣ B - A := by
  have h₁ : A = radialSquare P :=
    expand_injective (by decide : 0 < 2) (hA.trans (radial_square_expand P).symm)
  have h₂ : B = radialSquare A :=
    expand_injective (by decide : 0 < 2) (hB.trans (radial_square_expand A).symm)
  rw [h₂,h₁]
  exact radial_square_four P


/-- A factorization into linear reciprocal factors over any coefficient
extension is carried to the factorization with all parameters squared. -/
theorem radial_square_product {R ι : Type*} [CommRing R] [Fintype ι]
    (P : ℤ[X]) (z : ι → R)
    (hp : P.map (Int.castRingHom R) = ∏ i, (1 - C (z i) * X)) :
    (radialSquare P).map (Int.castRingHom R) = ∏ i, (1 - C (z i ^ 2) * X) := by
  apply expand_injective (by decide : 0 < 2)
  rw [← map_expand, radial_square_expand, Polynomial.map_mul, map_comp,
    Polynomial.map_neg, map_X, hp, prod_comp, ← Finset.prod_mul_distrib, _root_.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_comp, one_comp, mul_comp, C_comp, X_comp, _root_.map_sub, _root_.map_one,
    _root_.map_mul, expand_C, expand_X, C_pow]
  ring

/-- Both powered factorizations come from the same original factorization. -/
theorem radial_fourth_product {R ι : Type*} [CommRing R] [Fintype ι]
    (P : ℤ[X]) (z : ι → R)
    (hp : P.map (Int.castRingHom R) = ∏ i, (1 - C (z i) * X)) :
    (radialSquare (radialSquare P)).map (Int.castRingHom R) =
      ∏ i, (1 - C (z i ^ 4) * X) := by
  have h := radial_square_product (radialSquare P) (fun i => z i ^ 2)
    (radial_square_product P z hp)
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using h

end Frontier

#print axioms Frontier.radial_square_expand
#print axioms Frontier.radial_square_zero
#print axioms Frontier.radial_square_two
#print axioms Frontier.radial_square_lift
#print axioms Frontier.radial_square_four
#print axioms Frontier.radial_square_four_of_comp

#print axioms Frontier.radial_square_product
#print axioms Frontier.radial_fourth_product
