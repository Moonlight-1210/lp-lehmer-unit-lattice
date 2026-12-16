import RadialSharpSlit
import RadialSlit
import FiliMinerWindow

/-!
# Matching lower bound for the scalar slit model

The two logarithmic inequalities imply the strict quadratic budgets.
Splitting the normalized logarithms then gives the same critical window
as for algebraic units. No zero-sum assumption is required.
-/

namespace Frontier
open Filter Finset
open scoped Topology

private theorem sharp_slit_log (x : ℝ) :
    Real.log ((2 + Real.exp (max x 0) + Real.exp (-(max x 0))) / 4) = sharpSlit x := by
  let y := max x 0
  have he : (2 + Real.exp y + Real.exp (-y))/4 = Real.cosh (y/2)^2 := by
    have h := Real.cosh_two_mul (y/2)
    rw [show 2*(y/2) = y by ring, Real.cosh_eq y] at h
    linarith only [h, Real.cosh_sq_sub_sinh_sq (y/2)]
  change Real.log ((2 + Real.exp y + Real.exp (-y))/4) = 2 * Real.log (Real.cosh (y/2))
  rw [he, Real.log_pow]
  norm_num

private theorem sharp_strict_budget {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (h : ∀ s : ℝ, 0 < s → s ≤ ∑ i, (sharpSlit (s+2*t i) + sharpSlit (s+4*t i)))
    (s : ℝ) (hs : 0 < s) :
    4*s < ∑ i, ((max (s+2*t i) 0)^2 + (max (s+4*t i) 0)^2) := by
  apply radial_slit_sum_strict t s hs
  simp only [sharp_slit_log]
  exact h s hs

/-- Finite scalar estimate with the truncation error retained. -/
theorem radial_sharp_lower_finite {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (hd : 0 < Fintype.card ι)
    (ht : ∀ s : ℝ, 0 < s →
      s ≤ ∑ i, (sharpSlit (s+2*t i) + sharpSlit (s+4*t i)) ∧
      s ≤ ∑ i, (sharpSlit (s+2*(-t i)) + sharpSlit (s+4*(-t i))))
    (p T l : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) (hT : 1 ≤ T) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let d := (Fintype.card ι : ℝ)
    let g := d ^ ((p-2)/p)
    let M := (∑ i, (d*|t i|)^p)/d
    radialPhi l * (max (1-3/(2*T*g)) 0)^2 ≤ M*T^(2-p) + |l-g|/g := by
  intro d g M
  let y (i : ι) := d*|t i|
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hy (i : ι) : 0 ≤ y i := mul_nonneg hd'.le (abs_nonneg _)
  have hg : 0 < g := Real.rpow_pos_of_pos hd' _
  have ha := radial_phi_nonneg l hl hl'
  have hT' := zero_lt_one.trans_le hT
  by_cases hsmall : M ≤ 1
  · obtain ⟨u,v,hu,he,hv,hvg,hm⟩ := radial_window_power y hy hd p T hp hp' hT hsmall
    have hsplit (a : ℝ) (hpos : 0 < a) :
        8*a < radialWindowCost a u + (20+12*a/T)*v^2 := by
      have hb := radial_window_budget t hd
        (sharp_strict_budget t (fun s hs => (ht s hs).1))
        (sharp_strict_budget (fun i => -(t i)) (fun s hs => (ht s hs).2)) a hpos
      have hs := radial_window_split univ y (fun i _ => hy i) a u v T hpos.le hu hT'
        (by rw [card_univ]; exact he) (by rw [card_univ]; exact hv)
      rw [card_univ] at hs
      apply (mul_lt_mul_iff_right₀ hd').mp
      rw [show d*(8*a) = 8*d*a by ring]
      exact hb.trans_le hs
    exact window_attach u v T l _ _ g hT' ha hg hvg hm
      (radial_window_phi u v T l hu hT' hl hl' hsplit)
  · have h1 : 1 ≤ M := (lt_of_not_ge hsmall).le
    have hweak := le_mul_of_one_le_right (zero_le_one.trans h1)
      (Real.one_le_rpow hT (sub_nonneg.mpr hp'))
    exact window_easy T _ _ g l hT' hg ha
      (((radial_phi_le l hl hl').trans (by norm_num : (1:ℝ)/4 ≤ 1)).trans (h1.trans hweak))

/-- Eventual lower bound for the square of the power mean. Both signs
of the logarithmic constraints need only hold in sufficiently large dimensions. -/
theorem radial_sharp_lower (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (t : ∀ n, ι n → ℝ)
    (ht : ∀ᶠ n in atTop, ∀ s : ℝ, 0 < s →
      s ≤ ∑ i, (sharpSlit (s+2*t n i) + sharpSlit (s+4*t n i)) ∧
      s ≤ ∑ i, (sharpSlit (s+2*(-t n i)) + sharpSlit (s+4*(-t n i))))
    (p : ℕ → ℝ) (hp' : ∀ᶠ n in atTop, p n ≤ 2)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hd : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) atTop atTop)
    (he : Tendsto (fun n => (2-p n)*Real.log (Fintype.card (ι n))) atTop (𝓝 ell)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      radialPhi (Real.exp (-ell/2))-ε ≤
        ((∑ i, ((Fintype.card (ι n) : ℝ)*|t n i|)^(p n))/(Fintype.card (ι n):ℝ))^(2/p n) := by
  let d (n : ℕ) := (Fintype.card (ι n) : ℝ)
  let T (n : ℕ) := Real.exp (Real.sqrt (Real.log (d n)))
  let g (n : ℕ) := d n ^ ((p n-2)/p n)
  let M (n : ℕ) := (∑ i, (d n*|t n i|)^(p n))/d n
  let l := Real.exp (-ell/2)
  have hl : 0 < l := Real.exp_pos _
  have hl' : l ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hell])
  obtain ⟨hp2,hT,hpow,hg⟩ := radial_window_limits d p ell hd he
  have hM : ∀ᶠ n in atTop, 0 ≤ M n := by
    apply Eventually.of_forall
    intro n
    have hdn : 0 ≤ d n := Nat.cast_nonneg _
    exact div_nonneg (sum_nonneg fun _ _ =>
      Real.rpow_nonneg (mul_nonneg hdn (abs_nonneg _)) _) hdn
  apply radial_window_transfer_eventually T g p M l (radialPhi l) hl
    (radial_phi_nonneg l hl.le hl') hT hpow hg hp2 hM
  filter_upwards [ht, hp', hp2.eventually_const_lt (by norm_num : (1:ℝ) < 2),
    hd.eventually (eventually_gt_atTop 0)] with n htₙ hpₙ hp₁ hdₙ
  exact radial_sharp_lower_finite (t n) (Nat.cast_pos.mp hdₙ) htₙ (p n) (T n) l hp₁.le hpₙ
    (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)) hl.le hl'

end Frontier

#print axioms Frontier.radial_sharp_lower_finite
#print axioms Frontier.radial_sharp_lower
