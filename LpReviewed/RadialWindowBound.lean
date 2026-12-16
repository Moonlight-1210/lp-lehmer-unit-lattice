import RadialWindowPlace
import RadialWindowPower
import RadialWindowPhi

/-!
# A finite inequality with an error term depending only on d, p and T
-/

namespace Frontier
open Module NumberField Finset
variable {K : Type} [Field K] [NumberField K]

theorem radial_window_places (a : K) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p T l : ℝ)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hT : 1 ≤ T) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let d := (finrank ℚ K:ℝ)
    let g := d ^ ((p-2)/p)
    radialPhi l * (max (1-3/(2*T*g)) 0)^2 ≤
      (radialLp a radialLocalDegree p)^p*T^(2-p) + |l-g|/g := by
  intro d g
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hg : 0 < g := Real.rpow_pos_of_pos hd _
  have ha := radial_phi_nonneg l hl hl'
  have hT' := zero_lt_one.trans_le hT
  have ht1 := Real.one_le_rpow hT (sub_nonneg.mpr hp')
  have hmp := Real.rpow_nonneg (window_lp_nonneg a p) p
  have hweak := le_mul_of_one_le_right hmp ht1
  by_cases hint : IsIntegral ℤ a ∧ IsIntegral ℤ a⁻¹
  · let y := fun σ : K →ₐ[ℚ] ℂ => d*|Real.log ‖σ a‖|
    have hn : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact finrank_pos
    have harch : (∑ σ, y σ ^ p)/d ≤ (radialLp a radialLocalDegree p)^p :=
      window_arch_power a p (zero_lt_one.trans_le hp)
    by_cases hsmall : (∑ σ, y σ ^ p)/d ≤ 1
    · have hsplit := radial_window_power y (fun _ => mul_nonneg hd.le (abs_nonneg _))
        hn p T hp hp' hT
      simp only [AlgHom.card] at hsplit
      obtain ⟨u,v,hu,he,hv,hvg,hm⟩ := hsplit hsmall
      have h := radial_window_unit a hint.1 hint.2 hz ht u v T hu hT' he hv
      have hc := radial_window_phi u v T l hu hT' hl hl' h
      exact window_attach u v T l _ _ g hT' ha hg hvg
        (hm.trans (mul_le_mul_of_nonneg_right harch (by positivity))) hc
    · have h1 := (lt_of_not_ge hsmall).le.trans harch
      exact window_easy T _ _ g l hT' hg ha
        (((radial_phi_le l hl hl').trans (by norm_num : (1:ℝ)/4 ≤ 1)).trans (h1.trans hweak))
  · exact window_easy T _ _ g l hT' hg ha
      ((radial_phi_le l hl hl').trans ((window_nonunit_power a hz hint p hp hp').trans hweak))

end Frontier

#print axioms Frontier.radial_window_places
