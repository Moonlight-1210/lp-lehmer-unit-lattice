import FiliMiner
import RadialPairUnit

/-!
# Fili-Miner bounds with the paired constant
-/
namespace Frontier
open NumberField Module Finset
variable {K : Type} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private theorem paired_radial_rms (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hm : (2 : ℝ)/(3+Real.sqrt 2)^2 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2)) :
    Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (Fintype.card ι : ℝ) *
      Real.sqrt ((∑ i, (t i)^2) / Fintype.card ι) := by
  have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd
  refine (Real.sqrt_le_sqrt hm).trans_eq ?_
  calc
    _ = Real.sqrt ((Fintype.card ι : ℝ)^2 * ((∑ i, (t i)^2) / Fintype.card ι)) := by
        congr 1
        field_simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]

private theorem paired_radial_lp (t : ι → ℝ) (hd : 0 < Fintype.card ι) {p : ℝ} (hp : 2 ≤ p)
    (hm : (2 : ℝ)/(3+Real.sqrt 2)^2 ≤ (Fintype.card ι : ℝ) * (∑ i, (t i)^2)) :
    Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (Fintype.card ι : ℝ) *
      (((∑ i, |t i| ^ p) / Fintype.card ι) ^ (1 / p)) := by
  let d := (Fintype.card ι : ℝ)
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hp' : 0 < p := by linarith
  have hw : (∑ _ : ι, (1 : ℝ) / d) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change d * (1 / d) = 1
    field_simp
  have hsq (i : ι) : ((t i)^2) ^ (p / 2) = |t i| ^ p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (2 : ℝ) * (p / 2) = p by ring]
  have h := Real.arith_mean_le_rpow_mean univ (fun _ : ι => 1 / d)
    (fun i => (t i)^2) (fun _ _ => div_nonneg zero_le_one hd'.le) hw
    (fun i _ => sq_nonneg (t i)) (show 1 ≤ p / 2 by linarith)
  simp_rw [hsq] at h
  rw [← mul_sum, ← mul_sum, one_div d, inv_mul_eq_div, inv_mul_eq_div] at h
  have hn : 0 ≤ (∑ i, |t i| ^ p) / d :=
    div_nonneg (sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hd'.le
  refine (paired_radial_rms t hd hm).trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn, show (1 : ℝ) / (p / 2) * (1 / 2) = 1 / p by
    field_simp]

theorem paired_radial_unit_lp (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p : ℝ) (hp : 2 ≤ p) :
    Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (finrank ℚ K : ℝ) *
      (((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) / finrank ℚ K) ^ (1 / p)) := by
  have hd : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
  have hm := (radial_pair_unit a ha hi hz ht).le
  rw [← AlgHom.card ℚ K ℂ] at hm ⊢
  exact paired_radial_lp (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) hd hp hm

theorem paired_radial_unit_infty (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (finrank ℚ K : ℝ) * |Real.log ‖σ a‖| := by
  let u (σ : K →ₐ[ℚ] ℂ) := |Real.log ‖σ a‖|
  have hne : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card]
    exact finrank_pos
  have : Nonempty (K →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp hne
  obtain ⟨σ,_,hmax⟩ := Finset.exists_max_image univ u univ_nonempty
  refine ⟨σ, ?_⟩
  have hs : (∑ τ : K →ₐ[ℚ] ℂ, (Real.log ‖τ a‖)^2) ≤
      ∑ _ : K →ₐ[ℚ] ℂ, u σ ^ 2 := by
    refine sum_le_sum fun τ hτ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmax τ hτ) _
  rw [sum_const,card_univ,AlgHom.card,nsmul_eq_mul] at hs
  have hb := (radial_pair_unit a ha hi hz ht).le.trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  change 2/(3+Real.sqrt 2)^2 ≤ ((finrank ℚ K : ℝ) * u σ)^2
  exact hb.trans_eq (by ring)

private theorem paired_radial_log_two : Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ Real.log 2 := by
  refine le_trans (b := (1:ℝ)/2) (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩) ?_
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))

private theorem paired_radialLp_of_unit (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v)
    (p : ℝ) (hp : 2 ≤ p) : Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ radialLp a w p := by
  refine (paired_radial_unit_lp a ha hi hz ht p hp).trans ?_
  unfold radialLp
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (finsum_nonneg ?_)) (by positivity))
    (one_div_nonneg.mpr (by linarith))) (by positivity)
  exact fun u => mul_nonneg (hw u).le
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hw u).le) _)

private theorem paired_radial_lehmer_lp (a : K) (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1)
    (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v) (hd : ∀ v, w v ≤ finrank ℚ K)
    (p : ℝ) (hp : 2 ≤ p) : Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ radialLp a w p := by
  by_cases h : IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹
  · exact paired_radialLp_of_unit a h.1 h.2 hz ht w hw p hp
  obtain ⟨v,hv⟩ := radial_finite_gap a hz h
  exact paired_radial_log_two.trans (hv.trans
    (radialLp_of_large_place a hz w hw hd p (by linarith) v))

/-- At least one logarithmic absolute value witnesses the endpoint. -/
private theorem paired_radial_lehmer_infty (a : K) (hz : a ≠ 0) (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1)
    (w : FinitePlace K → ℝ) (hw : ∀ v, 0 < w v) (hd : ∀ v, w v ≤ finrank ℚ K) :
    (∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (finrank ℚ K : ℝ)*|Real.log ‖σ a‖|) ∨
    (∃ v : FinitePlace K, Real.sqrt (2/(3+Real.sqrt 2)^2) ≤
      (finrank ℚ K : ℝ) * (|Real.log (v a)| / w v)) := by
  by_cases h : IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹
  · exact Or.inl (paired_radial_unit_infty a h.1 h.2 hz ht)
  obtain ⟨v,hv⟩ := radial_finite_gap a hz h
  right
  refine ⟨v, paired_radial_log_two.trans (hv.trans ?_)⟩
  calc
    _ = w v * (|Real.log (v a)| / w v) := by rw [mul_comm, div_mul_cancel₀ _ (hw v).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd v) (div_nonneg (abs_nonneg _) (hw v).le)

theorem paired_fili_miner_lp (a : K) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p : ℝ) (hp : 2 ≤ p) :
    Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (finrank ℚ K : ℝ) *
      ((((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) +
          ∑ᶠ v : FinitePlace K, radialLocalDegree v *
            (|Real.log (v a)| / radialLocalDegree v) ^ p)
          / finrank ℚ K) ^ (1/p)) :=
  paired_radial_lehmer_lp a hz ht radialLocalDegree radial_local_pos radial_local_le p hp

theorem paired_fili_miner_infty (a : K) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    (∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (2/(3+Real.sqrt 2)^2) ≤ (finrank ℚ K : ℝ)*|Real.log ‖σ a‖|) ∨
    (∃ v : FinitePlace K, Real.sqrt (2/(3+Real.sqrt 2)^2) ≤
      (finrank ℚ K : ℝ) * (|Real.log (v a)| / radialLocalDegree v)) :=
  paired_radial_lehmer_infty a hz ht radialLocalDegree radial_local_pos radial_local_le

end Frontier

#print axioms Frontier.paired_radial_unit_lp
#print axioms Frontier.paired_radial_unit_infty
#print axioms Frontier.paired_fili_miner_lp
#print axioms Frontier.paired_fili_miner_infty
