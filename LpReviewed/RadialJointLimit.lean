import RadialEnvelopeUnit
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Limits for the joint logarithmic moment bounds

The dimension of the vectors and the ambient number field may vary at
every index. The lower limit is taken in the extended reals so that no
boundedness assumption on the sequence of second moments is required.
-/

namespace Frontier
open Finset Module Filter Topology

noncomputable def radialJointC : ℝ := Real.sqrt 2 / (3+Real.sqrt 2)

/-- The linear stability estimate forces the first moment to converge
when the second moment approaches the critical value. -/
theorem radial_joint_limit (U V : ℕ → ℝ) (huv : ∀ n, U n ≤ V n)
    (hb : ∀ n, (1-Real.sqrt 2/2)*(V n-U n) < (1+3*Real.sqrt 2/2)*V n - 1)
    (hv : Tendsto V atTop (𝓝 radialJointC)) :
    Tendsto U atTop (𝓝 radialJointC) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp : 0 < 1-Real.sqrt 2/2 := by nlinarith only [hs]
  have hc : (1+3*Real.sqrt 2/2)*radialJointC = 1 := by
    rw [radialJointC, ← mul_div_assoc, div_eq_iff (by positivity : 3+Real.sqrt 2 ≠ 0)]
    linarith only [hs]
  have ht := (((hv.const_mul (1+3*Real.sqrt 2/2)).sub_const 1).div_const (1-Real.sqrt 2/2))
  rw [hc, sub_self, zero_div] at ht
  have hgap : Tendsto (fun n => V n-U n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => sub_nonneg.mpr (huv n)) (fun n => ?_)
    rw [le_div_iff₀ hp, mul_comm]
    exact (hb n).le
  simpa only [sub_sub_cancel, sub_zero] using hv.sub hgap

/-- Exact normalized squared deviation for an arbitrary finite vector. -/
theorem radial_joint_square {ι : Type*} [Fintype ι] (t : ι → ℝ) (d : ℕ)
    (U V c : ℝ) (hd : 0 < d) (hcard : Fintype.card ι = d)
    (hU : (∑ i, |t i|) = U) (hV : (d:ℝ)*(∑ i, (t i)^2) = V^2) :
    (∑ i, ((d:ℝ)*|t i|-c)^2) / d = V^2-2*c*U+c^2 := by
  have hh : (∑ i, ((d:ℝ)*|t i|-c)^2) = (d:ℝ)*(V^2-2*c*U+c^2) := by
    calc
      _ = ∑ i, ((d:ℝ)^2*(t i)^2 - 2*c*d*|t i| + c^2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sub_sq, mul_pow, sq_abs]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
          card_univ, nsmul_eq_mul, hcard, hU, ← hV]
        ring
  rw [hh, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hd).ne']

/-- Convergence of the two absolute moments to the same value implies
vanishing mean square deviation, also for varying dimensions. -/
theorem radial_joint_square_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (t : ∀ n, ι n → ℝ) (d : ℕ → ℕ) (U V : ℕ → ℝ) (c : ℝ)
    (hd : ∀ n, 0 < d n) (hcard : ∀ n, Fintype.card (ι n) = d n)
    (hU : ∀ n, (∑ i, |t n i|) = U n)
    (hV : ∀ n, (d n:ℝ)*(∑ i, (t n i)^2) = (V n)^2)
    (lu : Tendsto U atTop (𝓝 c)) (lv : Tendsto V atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i, ((d n:ℝ)*|t n i|-c)^2) / d n) atTop (𝓝 0) := by
  have ht := ((lv.pow 2).sub (lu.const_mul (2*c))).add_const (c^2)
  rw [show c^2-2*c*c+c^2 = 0 by ring] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    (radial_joint_square (t n) (d n) (U n) (V n) c (hd n) (hcard n) (hU n) (hV n)).symm)

/-- The zero-first-moment regime, stated both by a lower limit and
by eventual real lower bounds for each positive tolerance. -/
theorem radial_joint_liminf (U V : ℕ → ℝ)
    (hb : ∀ n, 1 < Real.sqrt 5 * V n + 3/2 * U n) (hu : Tendsto U atTop (𝓝 0)) :
    ((1/Real.sqrt 5 : ℝ) : EReal) ≤ liminf (fun n => (V n : EReal)) atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1/Real.sqrt 5 - ε ≤ V n := by
  have ht : Tendsto (fun n => (1-3/2*U n)/Real.sqrt 5) atTop (𝓝 (1/Real.sqrt 5)) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hu.const_mul (3/2))).div_const (Real.sqrt 5)
  have hle (n : ℕ) : (1-3/2*U n)/Real.sqrt 5 ≤ V n := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 5)]
    linarith only [hb n]
  constructor
  · refine (EReal.tendsto_coe.mpr ht).liminf_eq.ge.trans ?_
    exact liminf_le_liminf (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hle n))
  · intro ε hε
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
    exact hn.le.trans (hle n)

/-- The two limiting implications for non-torsion algebraic units in
varying number fields. All embeddings are counted separately. -/
theorem radial_unit_joint_limit {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    (a : ∀ n, K n) (ha : ∀ n, IsIntegral ℤ (a n))
    (hi : ∀ n, IsIntegral ℤ (a n)⁻¹) (hz : ∀ n, a n ≠ 0)
    (ht : ∀ n, ∀ j : ℕ, 0 < j → (a n)^j ≠ 1) :
    let d := fun n => finrank ℚ (K n)
    let t := fun n (σ : K n →ₐ[ℚ] ℂ) => Real.log ‖σ (a n)‖
    let U := fun n => ∑ σ, |t n σ|
    let V := fun n => Real.sqrt ((d n:ℝ)*(∑ σ, (t n σ)^2))
    (Tendsto U atTop (𝓝 0) →
      ((1/Real.sqrt 5 : ℝ) : EReal) ≤ liminf (fun n => (V n : EReal)) atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 1/Real.sqrt 5 - ε ≤ V n) ∧
    (Tendsto V atTop (𝓝 radialJointC) →
      Tendsto U atTop (𝓝 radialJointC) ∧
      Tendsto (fun n => (∑ σ, ((d n:ℝ)*|t n σ|-radialJointC)^2) / d n) atTop (𝓝 0)) := by
  intro d t U V
  constructor
  · intro hu
    refine radial_joint_liminf U V (fun n => ?_) hu
    have h := (radial_unit_envelopes (a n) (ha n) (hi n) (hz n) (ht n)).2
      0 le_rfl (by norm_num)
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] using h
  · intro hv
    have hV (n : ℕ) : (d n:ℝ)*(∑ σ, (t n σ)^2) = (V n)^2 := by
      unfold V
      exact (Real.sq_sqrt (by positivity)).symm
    have huv (n : ℕ) : U n ≤ V n := by
      have hs : (U n)^2 ≤ (d n:ℝ)*(∑ σ, (t n σ)^2) := by
        simpa only [U, d, one_mul, one_pow, sq_abs, sum_const, card_univ,
          AlgHom.card, nsmul_eq_mul, mul_one] using
          sum_mul_sq_le_sq_mul_sq univ (fun _ : K n →ₐ[ℚ] ℂ => (1:ℝ)) (fun σ => |t n σ|)
      exact Real.le_sqrt (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity) |>.mpr hs
    have hu := radial_joint_limit U V huv
      (fun n => radial_unit_stability (a n) (ha n) (hi n) (hz n) (ht n)) hv
    exact ⟨hu, radial_joint_square_limit t d U V radialJointC
      (fun _ => finrank_pos) (fun n => AlgHom.card ℚ (K n) ℂ) (fun _ => rfl) hV hu hv⟩

end Frontier

#print axioms Frontier.radial_joint_limit
#print axioms Frontier.radial_joint_square
#print axioms Frontier.radial_joint_square_limit
#print axioms Frontier.radial_joint_liminf
#print axioms Frontier.radial_unit_joint_limit
