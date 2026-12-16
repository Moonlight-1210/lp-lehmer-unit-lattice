import RadialSharpProfile
import Mathlib.Data.Fintype.BigOperators
import RadialWindowLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Varying exponents in the two-level scalar construction

The long pair contributes an exponential discount in a logarithmic
window below exponent two. The dilation can vary with the dimension,
including a diagonal sequence tending to one.
-/

namespace Frontier
open Filter
open scoped Topology

/-- Normalized p-th moment with two exceptional coordinates in dimension d. -/
noncomputable def radialSharpMoment (d p q u v : ℝ) : ℝ :=
  q^p * ((1-2/d)*u^p + (d/2)^(p/2-1)*v^p)

private theorem sharp_tail_limit (d p : ℕ → ℝ) (ell : ℝ)
    (hd : Tendsto d atTop atTop)
    (he : Tendsto (fun n => (2-p n)*Real.log (d n)) atTop (𝓝 ell))
    (hp : Tendsto p atTop (𝓝 2)) :
    Tendsto (fun n => (d n/2)^(p n/2-1)) atTop (𝓝 (Real.exp (-ell/2))) := by
  have hz : Tendsto (fun n => (p n/2-1) * Real.log 2) atTop (𝓝 0) := by
    simpa only [div_self (by norm_num : (2:ℝ) ≠ 0), sub_self, zero_mul] using!
      (((hp.div_const 2).sub_const 1).mul_const (Real.log 2))
  have hl : Tendsto (fun n => Real.log (d n/2)*(p n/2-1)) atTop (𝓝 (-ell/2)) := by
    have hh := (he.neg.div_const 2).sub hz
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.log_div hn.ne' (by norm_num)]
    ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp hl).congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.rpow_def_of_pos (by positivity : 0 < d n/2)]
  rfl

/-- Both the p-th moment and the square of the p-th power mean converge.
A varying dilation q is allowed. -/
theorem radial_sharp_limit (d p q : ℕ → ℝ) (ell q₀ u v : ℝ)
    (hd : Tendsto d atTop atTop)
    (he : Tendsto (fun n => (2-p n)*Real.log (d n)) atTop (𝓝 ell))
    (hq : Tendsto q atTop (𝓝 q₀)) :
    let L := q₀^2 * (u^2 + Real.exp (-ell/2)*v^2)
    Tendsto (fun n => radialSharpMoment (d n) (p n) (q n) u v) atTop (𝓝 L) ∧
    Tendsto (fun n => (radialSharpMoment (d n) (p n) (q n) u v)^(2/p n)) atTop (𝓝 L) := by
  intro L
  have hp := (radial_window_limits d p ell hd he).1
  have ht := sharp_tail_limit d p ell hd he hp
  have hmain : Tendsto (fun n => 1-2/d n) atTop (𝓝 1) := by
    simpa only [sub_zero] using!
      (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hd)
  have hpos : (0:ℝ) < 2 := by norm_num
  have hu := (tendsto_const_nhds (x := u)).rpow hp (Or.inr hpos)
  have hv := (tendsto_const_nhds (x := v)).rpow hp (Or.inr hpos)
  have hq' := hq.rpow hp (Or.inr hpos)
  have hm : Tendsto (fun n => radialSharpMoment (d n) (p n) (q n) u v) atTop (𝓝 L) := by
    simpa only [radialSharpMoment, L, Real.rpow_two, one_mul] using!
      hq'.mul ((hmain.mul hu).add (ht.mul hv))
  have hx : Tendsto (fun n => 2/p n) atTop (𝓝 1) := by
    simpa only [div_self hpos.ne'] using!
      (tendsto_const_nhds (x := (2:ℝ))).div hp hpos.ne'
  exact ⟨hm, by simpa only [Real.rpow_one] using! hm.rpow hx (Or.inr zero_lt_one)⟩

/-- An optimal profile realizes the stated limit for every dilation
tending to one, subject to the limiting scalar inequalities. -/
theorem radial_sharp_limit_exists (d p : ℕ → ℝ) (ell : ℝ) (hell : 0 ≤ ell)
    (hd : Tendsto d atTop atTop)
    (he : Tendsto (fun n => (2-p n)*Real.log (d n)) atTop (𝓝 ell)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      (∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2) ∧
      ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 1) →
        Tendsto (fun n => radialSharpMoment (d n) (p n) (q n) u v)
          atTop (𝓝 (radialPhi (Real.exp (-ell/2)))) ∧
        Tendsto (fun n => (radialSharpMoment (d n) (p n) (q n) u v)^(2/p n))
          atTop (𝓝 (radialPhi (Real.exp (-ell/2)))) := by
  obtain ⟨u, v, hu, hv, hval, hprofile⟩ := radial_sharp_profile (Real.exp (-ell/2))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith only [hell]))
  refine ⟨u, v, hu, hv, hprofile, ?_⟩
  intro q hq
  simpa only [one_pow, one_mul, hval] using radial_sharp_limit d p q ell 1 u v hd he hq


/-- Dimension of the vector with n ordinary pairs and one exceptional pair. -/
noncomputable def radialSharpDim (n : ℕ) : ℝ := 2*((n:ℝ)+1)

/-- Opposite signs are indexed by Bool. The exceptional pair has index none. -/
noncomputable def radialSharpVector (n : ℕ) (q u v : ℝ) (i : Option (Fin n) × Bool) : ℝ :=
  let x := match i.1 with
    | none => q * (Real.sqrt ((n:ℝ)+1)*v)
    | some _ => q*u
  if i.2 then x / radialSharpDim n else -(x / radialSharpDim n)

theorem radial_sharp_dim_card (n : ℕ) :
    (Fintype.card (Option (Fin n) × Bool) : ℝ) = radialSharpDim n := by
  simp [radialSharpDim, mul_comm]

theorem radial_sharp_dim_tendsto : Tendsto radialSharpDim atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  unfold radialSharpDim
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem radial_sharp_vector_sum (n : ℕ) (q u v : ℝ) :
    ∑ i, radialSharpVector n q u v i = 0 := by
  simp [Fintype.sum_prod_type, radialSharpVector]

theorem radial_sharp_vector_moment (n : ℕ) (p q u v : ℝ)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∑ i, (radialSharpDim n * |radialSharpVector n q u v i|)^p)/radialSharpDim n =
      radialSharpMoment (radialSharpDim n) p q u v := by
  have hd : 0 < radialSharpDim n := by unfold radialSharpDim; positivity
  have hnorm (x : ℝ) (hx : 0 ≤ x) :
      radialSharpDim n * |x / radialSharpDim n| = x := by
    rw [abs_of_nonneg (div_nonneg hx hd.le), mul_div_cancel₀ _ hd.ne']
  have htail : 0 ≤ q * (Real.sqrt ((n:ℝ)+1)*v) := by positivity
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hhalf : radialSharpDim n/2 = (n:ℝ)+1 := by unfold radialSharpDim; ring
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool, radialSharpVector, ↓reduceIte, Bool.false_eq_true, abs_neg,
    hnorm _ htail, hnorm _ (mul_nonneg hq hu), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, radialSharpMoment, hhalf]
  rw [Real.mul_rpow hq (mul_nonneg (Real.sqrt_nonneg _) hv), Real.mul_rpow hq hu,
    Real.mul_rpow (Real.sqrt_nonneg _) hv, ← Real.rpow_div_two_eq_sqrt p hn.le,
    Real.rpow_sub_one hn.ne']
  unfold radialSharpDim
  field_simp
  ring


/-- For each finite logarithmic window, one fixed profile gives zero-sum
vectors attaining the moment limit for every sequence of dilations tending
to one. This statement concerns the limiting quadratic constraints. -/
theorem radial_sharp_vector_limit (p : ℕ → ℝ) (ell : ℝ) (hell : 0 ≤ ell)
    (he : Tendsto (fun n => (2-p n)*Real.log (radialSharpDim n)) atTop (𝓝 ell)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      (∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2) ∧
      ∀ q : ℕ → ℝ, Tendsto q atTop (𝓝 1) →
        let t := fun n => radialSharpVector n (q n) u v
        let M := fun n => (∑ i, (radialSharpDim n * |t n i|)^(p n))/radialSharpDim n
        (∀ n, ∑ i, t n i = 0) ∧
        Tendsto M atTop (𝓝 (radialPhi (Real.exp (-ell/2)))) ∧
        Tendsto (fun n => (M n)^(2/p n)) atTop (𝓝 (radialPhi (Real.exp (-ell/2)))) := by
  obtain ⟨u, v, hu, hv, hprofile, hlim⟩ :=
    radial_sharp_limit_exists radialSharpDim p ell hell radial_sharp_dim_tendsto he
  refine ⟨u, v, hu, hv, hprofile, ?_⟩
  intro q hq t M
  have heq : (fun n => radialSharpMoment (radialSharpDim n) (p n) (q n) u v) =ᶠ[atTop] M := by
    filter_upwards [hq.eventually_const_lt zero_lt_one] with n hn
    exact (radial_sharp_vector_moment n (p n) (q n) u v hn.le hu hv).symm
  obtain ⟨hm, hs⟩ := hlim q hq
  refine ⟨fun n => radial_sharp_vector_sum n (q n) u v, hm.congr' heq, hs.congr' ?_⟩
  filter_upwards [heq] with n hn
  exact congrArg (fun x : ℝ => x^(2/p n)) hn

end Frontier

#print axioms Frontier.radial_sharp_limit
#print axioms Frontier.radial_sharp_limit_exists

#print axioms Frontier.radial_sharp_dim_card
#print axioms Frontier.radial_sharp_dim_tendsto
#print axioms Frontier.radial_sharp_vector_sum
#print axioms Frontier.radial_sharp_vector_moment
#print axioms Frontier.radial_sharp_vector_limit
