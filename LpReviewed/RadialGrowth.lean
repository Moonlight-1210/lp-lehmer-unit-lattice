import RadialRational
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Frontier
open Filter
open scoped Topology

/-- The factorial in the Hankel bound loses against the quadratic power.
After taking the n-th power out, only n * C * r^(n-1) remains. -/
theorem radial_factorial_decay {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, (n.factorial : ℝ) * C ^ n * r ^ (n * (n - 1)) < 1 := by
  have ht := (tendsto_self_mul_const_pow_of_lt_one hr.le hr1).mul_const C
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr))
  refine ⟨N+1, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hsmall : (n : ℝ) * C * r ^ (n - 1) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hr).mp
    rw [one_mul, mul_assoc ((n : ℝ) * C), ← pow_succ, Nat.sub_add_cancel hn',
      mul_right_comm]
    exact hN n (by omega)
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (n : ℝ) ^ n * C ^ n * r ^ (n * (n - 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (pow_nonneg hC.le _))
        (pow_nonneg hr.le _)
    _ = ((n : ℝ) * C * r ^ (n - 1)) ^ n := by
      rw [Nat.mul_comm n (n-1), pow_mul, mul_pow, mul_pow]
    _ < 1 := pow_lt_one₀
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hC.le) (pow_nonneg hr.le _)) hsmall hn'.ne'

/-- For integer coefficients, the norm of any nonzero principal Hankel
determinant after complex embedding is at least one. -/
theorem radial_hankel_integrality (a : ℕ → ℤ) (n : ℕ)
    (h : ‖(radialHankel (fun i => (a i : ℂ)) n).det‖ < 1) :
    (radialHankel (fun i => (a i : ℂ)) n).det = 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => a (i.val + j.val)
  have hM : (radialHankel (fun i => (a i : ℂ)) n).det = (M.det : ℂ) := by
    rw [Int.cast_det]
    rfl
  rw [hM, Complex.norm_intCast, ← Int.cast_abs] at h
  rw [hM, Int.cast_eq_zero]
  by_contra hne
  have hle : 1 ≤ (↑|M.det| : ℝ) := by exact_mod_cast Int.one_le_abs hne
  exact (not_lt.mpr hle) h

/-- Constant terms do not affect the rationality criterion.
This matches the indexing of the contour functional on powers of z. -/
theorem radial_hankel_rational_shift {K : Type*} [Field K] (f : PowerSeries K)
    (h : ∃ N, ∀ n ≥ N,
      (radialHankel (fun i => PowerSeries.coeff (i + 1) f) n).det = 0) :
    ∃ p q : Polynomial K, q.coeff 0 = 1 ∧ (q : PowerSeries K) * f = p := by
  let a (i : ℕ) := PowerSeries.coeff (i + 1) f
  obtain ⟨p,q,hq,he⟩ := radial_hankel_rational a h
  let c := PowerSeries.constantCoeff f
  have hf : f = PowerSeries.C c + PowerSeries.mk a * PowerSeries.X := by
    apply PowerSeries.ext
    intro i
    cases i with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
        PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
        mul_zero, add_zero, c]
    | succ i =>
      rw [map_add, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero i),
        zero_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
  refine ⟨q * Polynomial.C c + p * Polynomial.X, q, hq, ?_⟩
  rw [hf, mul_add, ← mul_assoc, he, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

/-- The absolute integer series test, with the analytic determinant
estimate as the only growth hypothesis. -/
theorem radial_hankel_growth (a : PowerSeries ℤ) (A : ℝ) (hA : 0 < A)
    (hirr : ¬ ∃ p q : Polynomial ℂ, q.coeff 0 = 1 ∧
      (q : PowerSeries ℂ) * (PowerSeries.map (Int.castRingHom ℂ) a) = p)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖(radialHankel (fun i => (PowerSeries.coeff (R := ℤ) (i + 1) a : ℂ)) n).det‖ ≤
        (n.factorial : ℝ) * C ^ n * (A * (1 + ε)) ^ (n * (n - 1))) :
    1 ≤ A := by
  by_contra! hlt
  let ε := (1 - A) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have hr : 0 < A * (1 + ε) := mul_pos hA (add_pos zero_lt_one hε)
  have hr1 : A * (1 + ε) < 1 := by
    unfold ε
    nlinarith only [hlt, sq_nonneg (1 - A)]
  obtain ⟨C,hC,hb'⟩ := hb ε hε
  obtain ⟨N,hN⟩ := radial_factorial_decay hr hr1 hC
  apply hirr
  apply radial_hankel_rational_shift
  refine ⟨N, fun n hn => ?_⟩
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
  exact radial_hankel_integrality (fun i => PowerSeries.coeff (i + 1) a) n
    ((hb' n).trans_lt (hN n hn))

/-- The Leibniz formula yields the required quadratic exponent,
uniformly in the permutation and without any division by r. -/
theorem radial_det_entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {C r : ℝ}
    (h : ∀ i j, ‖M i j‖ ≤ C * r ^ (i.val + j.val)) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * C ^ n * r ^ (n * (n - 1)) := by
  rw [Matrix.det_apply]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), C ^ n * r ^ (n * (n - 1)) := by
      apply Finset.sum_le_sum
      intro σ _
      have hs (z : ℂ) : ‖Equiv.Perm.sign σ • z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsg | hsg
        · rw [hsg, one_smul]
        · rw [hsg, Units.neg_smul, one_smul, norm_neg]
      have hexp : (∑ i : Fin n, ((σ i).val + i.val)) = n * (n - 1) := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => i.val), ← mul_two,
          Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id_mul_two]
      rw [hs, norm_prod]
      calc
        _ ≤ ∏ i : Fin n, C * r ^ ((σ i).val + i.val) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, hexp]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]

/-- Unit lower-triangular changes of the polynomial basis on both
arguments preserve the determinant, including for complex coefficients. -/
theorem radial_det_change_basis {n : ℕ} (M Q : Matrix (Fin n) (Fin n) ℂ) {C r : ℝ}
    (ht : Q.IsLowerTriangular) (hd : ∀ i, Q i i = 1)
    (h : ∀ i j, ‖(Q * M * Q.transpose) i j‖ ≤ C * r ^ (i.val + j.val)) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * C ^ n * r ^ (n * (n - 1)) := by
  have hQ : Q.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Q ht]
    exact Finset.prod_eq_one fun i _ => hd i
  have hb := radial_det_entries _ h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ, one_mul, mul_one] at hb
  exact hb

/-- Integer series test with bounds on transformed moments. The analytic
input consists solely of a family of estimates in monic bases. -/
theorem radial_hankel_growth_basis (a : PowerSeries ℤ) (A : ℝ) (hA : 0 < A)
    (hirr : ¬ ∃ p q : Polynomial ℂ, q.coeff 0 = 1 ∧
      (q : PowerSeries ℂ) * (PowerSeries.map (Int.castRingHom ℂ) a) = p)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.IsLowerTriangular ∧ (∀ i, Q i i = 1) ∧
      ∀ i j, ‖(Q * radialHankel (fun k => (PowerSeries.coeff (R := ℤ) (k + 1) a : ℂ)) n *
        Q.transpose) i j‖ ≤ C * (A * (1 + ε)) ^ (i.val + j.val)) :
    1 ≤ A := by
  refine radial_hankel_growth a A hA hirr fun ε hε => ?_
  obtain ⟨C,hC,hM⟩ := hb ε hε
  refine ⟨C,hC, fun n => ?_⟩
  obtain ⟨Q,ht,hd,h⟩ := hM n
  exact radial_det_change_basis _ Q ht hd h

/-- The estimate in a monic polynomial basis implies the matrix estimate
of the preceding theorem, using the linear moment functional Λ. -/
theorem radial_hankel_growth_monic (a : PowerSeries ℤ) (A : ℝ) (hA : 0 < A)
    (hirr : ¬ ∃ p q : Polynomial ℂ, q.coeff 0 = 1 ∧
      (q : PowerSeries ℂ) * (PowerSeries.map (Int.castRingHom ℂ) a) = p)
    (Λ : Polynomial ℂ →ₗ[ℂ] ℂ)
    (hΛ : ∀ k : ℕ, Λ (Polynomial.X ^ k) = (PowerSeries.coeff (R := ℤ) (k + 1) a : ℂ))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (Q : ℕ → Polynomial ℂ), 0 < C ∧
      (∀ j : ℕ, (Q j).Monic ∧ (Q j).natDegree = j) ∧
      ∀ i j : ℕ, ‖Λ (Q i * Q j)‖ ≤ C * (A * (1 + ε)) ^ (i + j)) :
    1 ≤ A := by
  refine radial_hankel_growth_basis a A hA hirr fun ε hε => ?_
  obtain ⟨C,Q,hC,hQ,hb'⟩ := hb ε hε
  refine ⟨C,hC, fun n => ?_⟩
  let T : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (Q i.val).coeff j.val
  have ht : T.IsLowerTriangular := by
    intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (show (Q i.val).natDegree < j.val by rw [(hQ i.val).2]; exact hij)
  have hd (i : Fin n) : T i i = 1 := by
    have h := (hQ i.val).1.coeff_natDegree
    rw [(hQ i.val).2] at h
    exact h
  have hexp (i : Fin n) :
      Q i.val = ∑ j : Fin n, T i j • Polynomial.X ^ j.val := by
    have hdeg : (Q i.val).natDegree < n := by rw [(hQ i.val).2]; exact i.isLt
    have he := (Q i.val).as_sum_range_C_mul_X_pow' hdeg
    rw [Finset.sum_range] at he
    simp only [Polynomial.C_mul'] at he
    exact he
  refine ⟨T,ht,hd, fun i j => ?_⟩
  let b (k : ℕ) := (PowerSeries.coeff (R := ℤ) (k + 1) a : ℂ)
  have he : (T * radialHankel b n * T.transpose) i j = Λ (Q i.val * Q j.val) := by
    rw [hexp i, hexp j, Matrix.mul_apply, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_mul,
      map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_mul_assoc, mul_smul_comm, ← pow_add, map_smul, map_smul,
      hΛ, smul_eq_mul, smul_eq_mul]
    change T i l * b (l.val + k.val) * T j k = T i l * (T j k * b (l.val + k.val))
    rw [mul_assoc, mul_comm (b _)]
  exact he ▸ hb' i.val j.val

end Frontier

#print axioms Frontier.radial_factorial_decay
#print axioms Frontier.radial_hankel_integrality
#print axioms Frontier.radial_hankel_rational_shift
#print axioms Frontier.radial_hankel_growth
#print axioms Frontier.radial_det_entries
#print axioms Frontier.radial_det_change_basis
#print axioms Frontier.radial_hankel_growth_basis
#print axioms Frontier.radial_hankel_growth_monic
