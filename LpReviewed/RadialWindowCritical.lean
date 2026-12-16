import FiliMinerWindow

/-!
# Two explicit consequences for the research note
-/
namespace Frontier
open Filter Module NumberField Finset
open scoped Topology

theorem paired_radius_product {K : Type} [Field K] [NumberField K]
    (a : K) (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (B : ℝ)
    (hB : ∀ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ≤ B) :
    1/(3+Real.sqrt 2)^2 < (finrank ℚ K:ℝ)*B*∑ σ : K →ₐ[ℚ] ℂ, max (Real.log ‖σ a‖) 0 := by
  have h1 := radial_pair_unit a ha hi hz ht
  have h2 := radial_interpolate (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖)
    (radial_orbit_sum a ha hi hz) rfl hB
  rw [show (2:ℝ)/(3+Real.sqrt 2)^2 = 2*(1/(3+Real.sqrt 2)^2) by ring] at h1
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))]

theorem phi_full (ell : ℝ)
    (h : ell ≤ 2 * Real.log ((6 + 2*Real.sqrt 2)/5)) :
    radialPhi (Real.exp (-ell/2)) = 2/(3+Real.sqrt 2)^2 := by
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by unfold r; positivity
  have hD : 0 < (6+2*r)/5 := by positivity
  have he : 5/(6+2*r) ≤ Real.exp (-ell/2) := by
    rw [show 5/(6+2*r) = Real.exp (-Real.log ((6+2*r)/5)) by
      rw [Real.exp_neg,Real.exp_log hD,inv_div]]
    exact Real.exp_le_exp.mpr (by unfold r; linarith)
  have hhalf : 1/2 < 5/(6+2*r) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  have htop : 5/(6+2*r) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  unfold radialPhi
  rw [if_neg (not_le.mpr (hhalf.trans_le he))]
  split
  · rename_i h'
    rw [le_antisymm h' he]
    change 4*(5/(6+2*r))*(1-6*(5/(6+2*r))/5)/(15-14*(5/(6+2*r))) = 2/(3+r)^2
    have hn : 0 < 15-14*(5/(6+2*r)) := by linarith
    apply (div_eq_div_iff hn.ne' (by positivity)).mpr
    field_simp
    ring_nf
    all_goals
      rw [show r^3 = r*2 by rw [pow_succ,hr,mul_comm],hr]
      ring
  · rfl

theorem fili_miner_window_full (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    (a : ∀ n, K n) (hz : ∀ n, a n ≠ 0)
    (ht : ∀ n, ∀ j : ℕ, 0 < j → (a n)^j ≠ 1)
    (p : ℕ → ℝ) (hp : ∀ n, 1 ≤ p n) (hp' : ∀ n, p n ≤ 2)
    (ell : ℝ) (hell : 0 ≤ ell) (hc : ell ≤ 2 * Real.log ((6 + 2*Real.sqrt 2)/5))
    (hd : Tendsto (fun n => (finrank ℚ (K n) : ℝ)) atTop atTop)
    (he : Tendsto (fun n => (2-p n)*Real.log (finrank ℚ (K n))) atTop (𝓝 ell)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      2/(3+Real.sqrt 2)^2 - ε ≤ (radialLp (a n) radialLocalDegree (p n))^2 := by
  rw [← phi_full ell hc]
  exact fili_miner_window K a hz ht p hp hp' ell hell hd he

end Frontier

#print axioms Frontier.paired_radius_product
#print axioms Frontier.phi_full
#print axioms Frontier.fili_miner_window_full
