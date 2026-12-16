import FiliMiner

/-! Transfer between the normalized archimedean moment and all places. -/
namespace Frontier
open Module NumberField Finset
variable {K : Type} [Field K] [NumberField K]

theorem window_lp_nonneg (a : K) (p : ℝ) :
    0 ≤ radialLp a radialLocalDegree p := by
  unfold radialLp
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.rpow_nonneg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply add_nonneg
  · exact sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  · exact finsum_nonneg fun v => mul_nonneg (radial_local_pos v).le
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (radial_local_pos v).le) _)

theorem window_arch_power (a : K) (p : ℝ) (hp : 0 < p) :
    let d := (finrank ℚ K:ℝ)
    (∑ σ : K →ₐ[ℚ] ℂ, (d*|Real.log ‖σ a‖|) ^ p) / d ≤
      (radialLp a radialLocalDegree p)^p := by
  intro d
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let S := ∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p
  let W := ∑ᶠ v : FinitePlace K, radialLocalDegree v *
    (|Real.log (v a)| / radialLocalDegree v) ^ p
  have hs : 0 ≤ S := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hw : 0 ≤ W := finsum_nonneg fun v => mul_nonneg (radial_local_pos v).le
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (radial_local_pos v).le) _)
  have hsw := div_nonneg (add_nonneg hs hw) hd.le
  change _ ≤ (d*(((S+W)/d)^(1/p:ℝ)))^p
  rw [Real.mul_rpow hd.le (Real.rpow_nonneg hsw _), ← Real.rpow_mul hsw,
      one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  simp_rw [Real.mul_rpow hd.le (abs_nonneg _), ← mul_sum]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hw) hd.le) (Real.rpow_nonneg hd.le _)

theorem window_nonunit_power (a : K) (hz : a ≠ 0)
    (h : ¬ (IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹)) (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    1/4 ≤ (radialLp a radialLocalDegree p)^p := by
  obtain ⟨v,hv⟩ := radial_finite_gap a hz h
  have hl : (1:ℝ)/2 ≤ Real.log 2 :=
    le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))
  have hr := hl.trans (hv.trans (radialLp_of_large_place a hz radialLocalDegree
    radial_local_pos radial_local_le p hp v))
  calc
    _ = ((1:ℝ)/2)^(2:ℝ) := by rw [Real.rpow_two]; norm_num
    _ ≤ ((1:ℝ)/2)^p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp'
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hr (by linarith)

theorem window_attach (u v T l A M g : ℝ) (hT : 0 < T) (hA : 0 ≤ A)
    (hg : 0 < g) (hv : v^2 ≤ 1/g) (huv : u^2+g*v^2 ≤ M)
    (hc : A * (max (1-3*v^2/(2*T)) 0)^2 ≤ u^2+l*v^2) :
    A * (max (1-3/(2*T*g)) 0)^2 ≤ M + |l-g|/g := by
  have h : 3*v^2/(2*T) ≤ 3/(2*T*g) := by
    calc
      _ ≤ 3*(1/g)/(2*T) := by gcongr
      _ = _ := by field_simp
  have hv' := mul_le_mul_of_nonneg_left hv (abs_nonneg (l-g))
  rw [← mul_div_assoc, mul_one] at hv'
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left h _) le_rfl) 2) hA) ?_
  linarith only [hc,huv,hv',mul_le_mul_of_nonneg_right (le_abs_self (l-g)) (sq_nonneg v)]

theorem window_easy (T A M g l : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hA : 0 ≤ A) (hAM : A ≤ M) :
    A * (max (1-3/(2*T*g)) 0)^2 ≤ M + |l-g|/g := by
  have hb : max (1-3/(2*T*g)) 0 ≤ 1 :=
    max_le (sub_le_self _ (by positivity)) zero_le_one
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) hb 2) hA
  rw [one_pow,mul_one] at hc
  exact (hc.trans hAM).trans (le_add_of_nonneg_right (by positivity))

end Frontier

#print axioms Frontier.window_lp_nonneg
#print axioms Frontier.window_arch_power
#print axioms Frontier.window_nonunit_power
#print axioms Frontier.window_attach
#print axioms Frontier.window_easy
