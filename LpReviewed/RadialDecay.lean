import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Frontier
open Polynomial
open scoped Polynomial

/-- Product of the factors corresponding to the list of poles.
Multiple points are allowed and the order of the list has no significance. -/
def radialPoleProduct (l : List ℂ) : PowerSeries ℂ :=
  (l.map (fun z => 1 - PowerSeries.C z * PowerSeries.X)).prod

private def moment0 (f : PowerSeries ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (Polynomial.basisMonomials ℂ).constr ℂ (fun j => PowerSeries.coeff j f)

private theorem moment0_pow (f : PowerSeries ℂ) (k : ℕ) :
    moment0 f (X^k) = PowerSeries.coeff k f := by
  have hb : (Polynomial.basisMonomials ℂ) k = X^k := by
    simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
  unfold moment0
  rw [← hb, Module.Basis.constr_basis]

private theorem moment0_one (f : PowerSeries ℂ) :
    moment0 f 1 = PowerSeries.constantCoeff f := by
  simpa only [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using moment0_pow f 0

/-- The shifted moment functional on polynomials. -/
def radialLambda (f : PowerSeries ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := moment0 f (X * P)
  map_add' u v := by rw [mul_add, map_add]
  map_smul' c u := by rw [mul_smul_comm, map_smul]; rfl

theorem radialLambda_X_pow (f : PowerSeries ℂ) (k : ℕ) :
    radialLambda f (X^k) = PowerSeries.coeff (k+1) f := by
  change moment0 f (X * X ^ k) = _
  rw [← pow_succ', moment0_pow]

theorem radialLambda_sum (f : PowerSeries ℂ) (P : ℂ[X]) :
    radialLambda f P = ∑ k ∈ P.support, P.coeff k * PowerSeries.coeff (k+1) f := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.C_mul', map_sum, map_smul, smul_eq_mul, radialLambda_X_pow]

private theorem moment0_X_factor (f : PowerSeries ℂ) (z : ℂ) (P : ℂ[X]) :
    moment0 f (X * P) - z * moment0 f P =
    moment0 (f * (1 - PowerSeries.C z * PowerSeries.X)) (X * P) := by
  induction P using Polynomial.induction_on' with
  | add A B ha hb =>
    simp only [mul_add, map_add]
    rw [← ha, ← hb]
    ring
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', mul_smul_comm,
      ← pow_succ', map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      moment0_pow, moment0_pow, moment0_pow, mul_sub f, mul_one, map_sub,
      ← mul_assoc f, mul_comm f (PowerSeries.C z), PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_C_mul]
    ring

private theorem moment0_X_poly (B P : ℂ[X]) :
    moment0 (B : PowerSeries ℂ) (X * P) =
    moment0 (B.divX : PowerSeries ℂ) P := by
  induction P using Polynomial.induction_on' with
  | add A D ha hd =>
    rw [mul_add, map_add, ha, hd, map_add]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', mul_smul_comm,
      ← pow_succ', map_smul, map_smul, moment0_pow, moment0_pow,
      Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_divX]

private theorem moment0_X_poly_const (B : ℂ[X]) (hB : B.natDegree = 0) (P : ℂ[X]) :
    moment0 (B : PowerSeries ℂ) (X * P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add A D ha hd =>
    rw [mul_add, map_add, ha, hd, zero_add]
  | monomial j c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', mul_smul_comm,
      ← pow_succ', map_smul, moment0_pow, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]

/-- Uniform control of the error made by replacing multiplication by X by
evaluation at a point passes to multiplication by every fixed polynomial. -/
private theorem radial_error {ι : Type} (L : ι → ℂ[X] →ₗ[ℂ] ℂ) (z : ι → ℂ)
    {M q : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖z i‖ ≤ M)
    (p : ℂ[X])
    (hX : ∀ g : ℂ[X], ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : ι) (k : ℕ),
      ‖L i (X * (p^k*g)) - z i * L i (p^k*g)‖ ≤ D*q^k)
    (g u : ℂ[X]) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : ι) (k : ℕ),
      ‖L i (u * (p^k*g)) - u.eval (z i) * L i (p^k*g)‖ ≤ D*q^k := by
  induction u using Polynomial.induction_on with
  | C a =>
    refine ⟨0, le_rfl, fun i k => ?_⟩
    simp only [Polynomial.C_mul', map_smul, smul_eq_mul, eval_C, sub_self, norm_zero, zero_mul, le_refl]
  | add a b ha hb =>
    obtain ⟨A,hA,hA'⟩ := ha
    obtain ⟨B,hB,hB'⟩ := hb
    refine ⟨A+B, add_nonneg hA hB, fun i k => ?_⟩
    rw [add_mul, map_add, eval_add, add_mul, add_sub_add_comm, add_mul]
    exact norm_add_le_of_le (hA' i k) (hB' i k)
  | monomial n a ih =>
    let w := C a * X ^ n
    obtain ⟨A,hA,hA'⟩ := ih
    obtain ⟨B,hB,hB'⟩ := hX (w*g)
    refine ⟨B+M*A, add_nonneg hB (mul_nonneg hM0 hA), fun i k => ?_⟩
    have he : C a * X ^ (n+1) = X * w := by unfold w; ring
    have hs : p ^ k * (w*g) = w * (p^k*g) := by ring
    have h1 := hB' i k
    rw [hs] at h1
    have h2 : ‖z i * (L i (w * (p^k*g)) - w.eval (z i) * L i (p^k*g))‖ ≤ M*A*q^k := by
      rw [norm_mul, mul_assoc M]
      exact mul_le_mul (hM i) (hA' i k) (norm_nonneg _) hM0
    rw [he, eval_mul, eval_X, mul_assoc X, mul_assoc (z i), add_mul]
    have h := norm_add_le_of_le h1 h2
    rw [mul_sub (z i), sub_add_sub_cancel] at h
    exact h

private theorem radial_eval_bound {ι : Type} (z : ι → ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖z i‖ ≤ M) (g : ℂ[X]) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i : ι, ‖g.eval (z i)‖ ≤ D := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨A,hA,hA'⟩ := ha
    obtain ⟨B,hB,hB'⟩ := hb
    refine ⟨A+B, add_nonneg hA hB, fun i => ?_⟩
    rw [eval_add]
    exact norm_add_le_of_le (hA' i) (hB' i)
  | monomial n a =>
    refine ⟨‖a‖*M^n, mul_nonneg (norm_nonneg _) (pow_nonneg hM0 n), fun i => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X,
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM i) n)
      (norm_nonneg _)

/-- The scalar recursion has an exponential bound with a positive margin q-r. -/
private theorem radial_transfer {ι : Type} (L : ι → ℂ[X] →ₗ[ℂ] ℂ) (z : ι → ℂ)
    {M r q : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖z i‖ ≤ M)
    (p : ℂ[X]) (hr : 0 ≤ r) (hrq : r < q) (hp : ∀ i, ‖p.eval (z i)‖ ≤ r)
    (h1 : ∃ b : ℝ, 0 ≤ b ∧ ∀ i, ‖L i 1‖ ≤ b)
    (hX : ∀ g : ℂ[X], ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : ι) (k : ℕ),
      ‖L i (X * (p^k*g)) - z i * L i (p^k*g)‖ ≤ D*q^k)
    (g : ℂ[X]) :
    ∃ D : ℝ, 0 < D ∧ ∀ (i : ι) (k : ℕ), ‖L i (p^k*g)‖ ≤ D*q^k := by
  obtain ⟨b,hb,hb'⟩ := h1
  obtain ⟨U,hU,hU'⟩ := radial_eval_bound z hM0 hM g
  obtain ⟨V,hV,hV'⟩ := radial_error L z hM0 hM p hX 1 g
  obtain ⟨T,hT,hT'⟩ := radial_error L z hM0 hM p hX g p
  let D := V + U*b + T/(q-r) + 1
  have hgap := sub_pos.mpr hrq
  have hD : 0 < D := by unfold D; positivity
  have hbase : V + U*b ≤ D := by
    unfold D
    exact le_trans (le_add_of_nonneg_right (div_nonneg hT hgap.le))
      (le_add_of_nonneg_right zero_le_one)
  have hrec : T ≤ D * (q-r) := by
    apply (div_le_iff₀ hgap).mp
    unfold D
    exact le_trans (le_add_of_nonneg_left (add_nonneg hV (mul_nonneg hU hb)))
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨D,hD, fun i k => ?_⟩
  induction k with
  | zero =>
    rw [pow_zero, one_mul, pow_zero, mul_one]
    have hv := hV' i 0
    simp only [pow_zero, mul_one] at hv
    have hz : ‖g.eval (z i) * L i 1‖ ≤ U*b := by
      rw [norm_mul]
      exact mul_le_mul (hU' i) (hb' i) (norm_nonneg _) hU
    have h := norm_add_le_of_le hv hz
    rw [sub_add_cancel] at h
    exact h.trans hbase
  | succ k ih =>
    have hz : ‖p.eval (z i) * L i (p^k*g)‖ ≤ r*(D*q^k) := by
      rw [norm_mul]
      exact mul_le_mul (hp i) ih (norm_nonneg _) hr
    have h := norm_add_le_of_le (hT' i k) hz
    rw [sub_add_cancel, ← mul_assoc p, ← pow_succ'] at h
    refine h.trans ?_
    calc
      _ ≤ D*(q-r)*q^k + r*(D*q^k) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hrec
          (pow_nonneg (hr.trans hrq.le) k)) _
      _ = D*q^(k+1) := by rw [pow_succ]; ring

private theorem radial_polynomial_base (p : ℂ[X]) {r q : ℝ} (hr : 0 ≤ r)
    (hrq : r < q) (hp0 : ‖p.eval 0‖ ≤ r) (N : ℕ)
    (B : ℂ[X]) (hB : B.natDegree ≤ N) (g : ℂ[X]) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
      ‖moment0 (B : PowerSeries ℂ) (p^k*g)‖ ≤ D*q^k := by
  induction N generalizing B g with
  | zero =>
    have ht := radial_transfer (ι := Unit) (fun _ => moment0 (B : PowerSeries ℂ))
      (fun _ => 0) (M := 0) le_rfl (fun _ => by rw [norm_zero]) p hr hrq
      (fun _ => hp0) ⟨_,norm_nonneg _,fun _ => le_rfl⟩
      (fun v => ⟨0,le_rfl,fun _ k => by
        rw [zero_mul, sub_zero, moment0_X_poly_const B (by omega), norm_zero, zero_mul]⟩) g
    obtain ⟨D,hD,hd⟩ := ht
    exact ⟨D,hD,hd ()⟩
  | succ n ih =>
    have hdeg : B.divX.natDegree ≤ n := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
    have ht := radial_transfer (ι := Unit) (fun _ => moment0 (B : PowerSeries ℂ))
      (fun _ => 0) (M := 0) le_rfl (fun _ => by rw [norm_zero]) p hr hrq
      (fun _ => hp0) ⟨_,norm_nonneg _,fun _ => le_rfl⟩
      (fun v => by
        obtain ⟨D,hD,hd⟩ := ih B.divX hdeg v
        refine ⟨D,hD.le,fun _ k => ?_⟩
        rw [zero_mul, sub_zero, moment0_X_poly]
        exact hd k) g
    obtain ⟨D,hD,hd⟩ := ht
    exact ⟨D,hD,hd ()⟩

private theorem radial_poles_const (l : List ℂ) :
    PowerSeries.constantCoeff (radialPoleProduct l) = 1 := by
  induction l with
  | nil => simp [radialPoleProduct]
  | cons z l ih =>
    change PowerSeries.constantCoeff ((1 - PowerSeries.C z * PowerSeries.X) *
      radialPoleProduct l) = 1
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero, ih, one_mul]

private structure RadialStep (E : Set ℂ) (B : ℂ[X]) (m : ℕ) where
  f : PowerSeries ℂ
  z : ℂ
  l : List ℂ
  hz : z ∈ E
  hl : l.length = m
  he : ∀ x ∈ l, x ∈ E
  heq : f * radialPoleProduct (z :: l) = (B : PowerSeries ℂ)

private theorem radial_decay_unshifted (E : Set ℂ) (M : ℝ) (hM : ∀ z ∈ E, ‖z‖ ≤ M)
    (h0 : (0 : ℂ) ∈ E) (p B g : ℂ[X]) (r q : ℝ) (hr : 0 ≤ r) (hrq : r < q)
    (hp : ∀ z ∈ E, ‖p.eval z‖ ≤ r) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : List ℂ, l.length = m → (∀ z ∈ l, z ∈ E) →
      ∀ f : PowerSeries ℂ, f * radialPoleProduct l = (B : PowerSeries ℂ) →
      ∀ k : ℕ, ‖moment0 f (p^k*g)‖ ≤ D*q^k := by
  induction m generalizing g with
  | zero =>
    obtain ⟨D,hD,hd⟩ := radial_polynomial_base p hr hrq (hp 0 h0) B.natDegree B le_rfl g
    refine ⟨D,hD,fun l hl _ f hf k => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp only [radialPoleProduct, List.map_nil, List.prod_nil, mul_one] at hf
    rw [hf]
    exact hd k
  | succ m ih =>
    have hM0 := (norm_nonneg (0 : ℂ)).trans (hM 0 h0)
    let L (i : RadialStep E B m) := moment0 i.f
    let z (i : RadialStep E B m) := i.z
    have h1 (i : RadialStep E B m) : L i 1 = B.coeff 0 := by
      have h := congrArg PowerSeries.constantCoeff i.heq
      rw [map_mul, radial_poles_const, mul_one, Polynomial.constantCoeff_coe] at h
      exact (moment0_one _).trans h
    have herr (v : ℂ[X]) :
        ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : RadialStep E B m) (k : ℕ),
          ‖L i (X * (p^k*v)) - z i * L i (p^k*v)‖ ≤ D*q^k := by
      obtain ⟨D,hD,hd⟩ := ih (X*v)
      refine ⟨D,hD.le,fun i k => ?_⟩
      unfold L z
      rw [moment0_X_factor, mul_left_comm X (p^k) v]
      apply hd i.l i.hl i.he
      rw [mul_assoc]
      exact i.heq
    obtain ⟨D,hD,hd⟩ := radial_transfer L z hM0 (fun i => hM _ i.hz) p hr hrq
      (fun i => hp _ i.hz) ⟨‖B.coeff 0‖,norm_nonneg _,fun i => by rw [h1]⟩ herr g
    refine ⟨D,hD,fun l hl he f hf k => ?_⟩
    cases l with
    | nil => simp at hl
    | cons x xs =>
      have hx : x ∈ E := he x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, y ∈ E := fun y hy => he y (List.mem_cons_of_mem x hy)
      exact hd ⟨f,x,xs,hx,Nat.succ.inj hl,hxs,hf⟩ k

/-- A uniform exponential bound for the moments of a finite-pole formal
series, with fixed numerator and pole count. The constant works for all
lists in E, including collisions and repetitions. -/
theorem radial_decay (E : Set ℂ) (M : ℝ) (hM : ∀ z ∈ E, ‖z‖ ≤ M)
    (h0 : (0 : ℂ) ∈ E) (p B g : ℂ[X]) (r q : ℝ) (hr : 0 ≤ r) (hrq : r < q)
    (hp : ∀ z ∈ E, ‖p.eval z‖ ≤ r) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : List ℂ, l.length = m → (∀ z ∈ l, z ∈ E) →
      ∀ f : PowerSeries ℂ, f * radialPoleProduct l = (B : PowerSeries ℂ) →
      ∀ k : ℕ, ‖radialLambda f (p^k*g)‖ ≤ D*q^k := by
  obtain ⟨D,hD,hd⟩ := radial_decay_unshifted E M hM h0 p B (X*g) r q hr hrq hp m
  refine ⟨D,hD,fun l hl he f hf k => ?_⟩
  change ‖moment0 f (X * (p^k*g))‖ ≤ D*q^k
  rw [mul_left_comm X (p^k) g]
  exact hd l hl he f hf k

end Frontier
end

#print axioms Frontier.radialLambda_X_pow
#print axioms Frontier.radialLambda_sum
#print axioms Frontier.radial_decay
