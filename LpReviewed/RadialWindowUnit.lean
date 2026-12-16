import RadialAllScales
import RadialWindowMean

/-! The scaled two-sided inequality for a finite algebraic orbit. -/
namespace Frontier
open Finset Module

private theorem window_single (s t d k : ℝ) (hs : 0 < s) (hd : 0 < d) (hk : 0 ≤ k) :
    d^2*((max (s+k*t) 0)^2+(max (s+k*(-t)) 0)^2) =
      radialQuadratic (d*s) (k*(d*|t|)) := by
  have he (x : ℝ) : max (d*x) 0 = d*max x 0 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd.le h),mul_zero]
    · rw [max_eq_left h,max_eq_left (mul_nonneg hd.le h)]
  unfold radialQuadratic
  rw [show d*s-k*(d*|t|)=d*(s-k*|t|) by ring, he]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h, max_eq_left (by positivity : 0 ≤ s+k*t),
      mul_neg, ← sub_eq_add_neg]
    ring
  · rw [abs_of_nonpos h, max_eq_left (add_nonneg hs.le (mul_nonneg hk (neg_nonneg.mpr h))), show s-k*(-t)=s+k*t by ring]
    ring

theorem radial_window_budget {ι : Type*} [Fintype ι] (t : ι → ℝ) (hd : 0 < Fintype.card ι)
    (hp : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*t i) 0)^2+(max (s+4*t i) 0)^2))
    (hm : ∀ s : ℝ, 0 < s →
      4*s < ∑ i, ((max (s+2*(-t i)) 0)^2+(max (s+4*(-t i)) 0)^2))
    (a : ℝ) (ha : 0 < a) :
    8*(Fintype.card ι:ℝ)*a < ∑ i, radialWindowCost a ((Fintype.card ι:ℝ)*|t i|) := by
  let d : ℝ := Fintype.card ι
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  let s := a/d
  have hs : 0 < s := div_pos ha hd'
  have hds : d*s = a := mul_div_cancel₀ _ hd'.ne'
  have h := mul_lt_mul_of_pos_left (add_lt_add (hp s hs) (hm s hs)) (sq_pos_of_pos hd')
  rw [← sum_add_distrib, mul_sum, show d^2*(4*s+4*s)=8*d*a by rw [← hds]; ring] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  unfold radialWindowCost
  change _ = radialQuadratic a (2*(d*|t i|)) + radialQuadratic a (4*(d*|t i|))
  rw [← hds, ← window_single s (t i) d 2 hs hd' (by norm_num),
    ← window_single s (t i) d 4 hs hd' (by norm_num)]
  ring

theorem radial_window_unit {K : Type} [Field K] [NumberField K] (a : K)
    (ha : IsIntegral ℤ a) (hi : IsIntegral ℤ a⁻¹) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (u v T : ℝ) (hu : 0 ≤ u) (hT : 0 < T) :
    let d := (finrank ℚ K:ℝ)
    let y := fun σ : K →ₐ[ℚ] ℂ => d*|Real.log ‖σ a‖|
    (∑ σ, (if y σ ≤ T then y σ else 0)^2) = d*u^2 →
    (∑ σ, (y σ)^2) = d*(u^2+v^2) →
    ∀ c : ℝ, 0 < c → 8*c < radialWindowCost c u + (20+12*c/T)*v^2 := by
  intro d y he hv c hc
  have hit (j : ℕ) (hj : 0 < j) : (a⁻¹)^j ≠ 1 := by
    rw [inv_pow, ne_eq, inv_eq_one]
    exact ht j hj
  have hd : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
  have hm := radial_all_scales a⁻¹ hi (inv_ne_zero hz) hit
  simp only [map_inv₀, norm_inv, Real.log_inv] at hm
  have hb := radial_window_budget (fun σ : K →ₐ[ℚ] ℂ => Real.log ‖σ a‖) hd
    (radial_all_scales a ha hz ht) hm c hc
  rw [AlgHom.card] at hb
  have hd' : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hb' := radial_window_split univ y (by intro i _; unfold y; positivity)
    c u v T hc.le hu hT (by rw [card_univ, AlgHom.card]; exact he)
    (by rw [card_univ, AlgHom.card]; exact hv)
  rw [card_univ, AlgHom.card] at hb'
  apply (mul_lt_mul_iff_right₀ hd').mp
  rw [show d*(8*c)=8*d*c by ring]
  exact hb.trans_le hb'

end Frontier

#print axioms Frontier.radial_window_budget
#print axioms Frontier.radial_window_unit
