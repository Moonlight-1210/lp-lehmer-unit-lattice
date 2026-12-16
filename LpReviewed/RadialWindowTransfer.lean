import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace Frontier

theorem radial_window_transfer_eventually (T g p M : ℕ → ℝ) (l A : ℝ)
    (hl : 0 < l) (hA : 0 ≤ A)
    (hT : Tendsto T atTop atTop)
    (hpow : Tendsto (fun n => T n ^ (2-p n)) atTop (𝓝 1))
    (hg : Tendsto g atTop (𝓝 l)) (hp : Tendsto p atTop (𝓝 2))
    (hm : ∀ᶠ n in atTop, 0 ≤ M n)
    (hs : ∀ᶠ n in atTop, A * (max (1-3/(2*T n*g n)) 0)^2 ≤ M n*T n^(2-p n) + |l-g n|/g n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A-ε ≤ (M n)^(2/p n) := by
  let L (n : ℕ) := (A * (max (1-3/(2*T n*g n)) 0)^2 - |l-g n|/g n) / T n^(2-p n)
  have hrate : Tendsto (fun n => 3 / (2*T n*g n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((hT.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_mul_pos hl hg)
  have hdiff : Tendsto (fun n => |l - g n|/g n) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_div] using!
      ((tendsto_const_nhds (x := l)).sub hg).abs.div hg hl.ne'
  have hmain : Tendsto (fun n => A * (max (1 - 3/(2*T n*g n)) 0)^2) atTop (𝓝 A) := by
    have h : Tendsto (fun n => 1 - 3/(2*T n*g n)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hrate
    simpa only [max_eq_left zero_le_one, one_pow, mul_one] using
      (tendsto_const_nhds (x := A)).mul ((h.max (tendsto_const_nhds (x := (0:ℝ)))).pow 2)
  have hL : Tendsto L atTop (𝓝 A) := by
    simpa only [sub_zero, div_one] using! (hmain.sub hdiff).div hpow one_ne_zero
  have hcore : Tendsto (fun n => max (L n) 0) atTop (𝓝 A) := by
    simpa only [max_eq_left hA] using hL.max (tendsto_const_nhds (x := (0:ℝ)))
  have hexp : Tendsto (fun n => 2/p n) atTop (𝓝 1) := by
    simpa only [div_self (show (2:ℝ) ≠ 0 by norm_num)] using!
      (tendsto_const_nhds (x := (2:ℝ))).div hp (by norm_num)
  have hlim := hcore.rpow hexp (Or.inr zero_lt_one)
  rw [Real.rpow_one] at hlim
  intro ε hε
  filter_upwards [hlim.eventually_const_lt (sub_lt_self A hε),
    hpow.eventually_const_lt zero_lt_one, hexp.eventually_const_lt zero_lt_one, hm, hs]
    with n hn ht he hm' hs'
  have key : L n ≤ M n := (div_le_iff₀ ht).2 (sub_le_iff_le_add.2 hs')
  exact hn.le.trans (Real.rpow_le_rpow (le_max_right _ _) (max_le key hm') he.le)

theorem radial_window_transfer (T g p M : ℕ → ℝ) (l A : ℝ)
    (hl : 0 < l) (hA : 0 ≤ A) (ha : A ≤ 1/4)
    (hT : Tendsto T atTop atTop)
    (hpow : Tendsto (fun n => T n ^ (2-p n)) atTop (𝓝 1))
    (hg : Tendsto g atTop (𝓝 l)) (hp : Tendsto p atTop (𝓝 2))
    (hm : ∀ n, 0 ≤ M n)
    (hs : ∀ n, A * (max (1-3/(2*T n*g n)) 0)^2 ≤ M n*T n^(2-p n) + |l-g n|/g n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A-ε ≤ (M n)^(2/p n) := by
  intro ε hε
  by_cases he : ε < 1 / 4
  · exact radial_window_transfer_eventually T g p M l A hl hA hT hpow hg hp
      (Eventually.of_forall hm) (Eventually.of_forall hs) ε hε
  · exact Eventually.of_forall fun n =>
      (sub_nonpos.mpr (ha.trans (le_of_not_gt he))).trans (Real.rpow_nonneg (hm n) _)

end Frontier

#print axioms Frontier.radial_window_transfer_eventually
#print axioms Frontier.radial_window_transfer
