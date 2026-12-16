import RadialSharpSlit
import RadialSharpDilation

namespace Frontier
open Filter
open scoped Topology
noncomputable section

def sharpCost (s t : ℝ) := sharpSlit (s+2*t) + sharpSlit (s+4*t)

private theorem sharp_uniform (s m x : ℝ) (hs : 0 < s) (hm : 0 ≤ m) (hx : x ≤ s+4*m) :
    (max x 0)^2 ≤ (4+2*s+8*m)*sharpSlit x := by
  refine (sharp_slit_lower x).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [max_le hx (show 0 ≤ s+4*m by positivity)]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh _))

theorem sharp_pair_cost (s t m : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hm : t ≤ m) :
    radialWindow s t ≤ (4+2*s+8*m)*(sharpCost s t + sharpCost s (-t)) := by
  have hi := sharp_uniform s m _ hs (ht.trans hm) (show s+2*t ≤ s+4*m by linarith)
  have hj := sharp_uniform s m _ hs (ht.trans hm) (show s+4*t ≤ s+4*m by linarith)
  rw [max_eq_left (by positivity : 0 ≤ s+2*t)] at hi
  rw [max_eq_left (by positivity : 0 ≤ s+4*t)] at hj
  unfold radialWindow sharpCost
  rw [mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  linarith only [hi, hj, sharp_uniform s m _ hs (ht.trans hm) (show s-2*t ≤ s+4*m by linarith),
    sharp_uniform s m _ hs (ht.trans hm) (show s-4*t ≤ s+4*m by linarith)]

private theorem sharp_total (n : ℕ) (q u v : ℝ) (f : ℝ → ℝ) :
    let w := q / radialSharpDim n
    let t := w*(Real.sqrt ((n:ℝ)+1)*v)
    (∑ i, f (radialSharpVector n q u v i)) =
      n*(f (w*u) + f (-(w*u))) + (f t + f (-t)) := by
  intro w t
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, radialSharpVector,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Bool.false_eq_true,
    if_true, if_false]
  unfold t w
  ring_nf

theorem sharp_both_signs (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ a : ℝ, 0 ≤ a → 8*a ≤ radialWindow a u + 20*v^2)
    (hd : 0 < sharpDen n u v) (s : ℝ) (hs : 0 < s) :
    let t := radialSharpVector n (sharpDen n u v)⁻¹ u v
    s < ∑ i, sharpCost s (t i) ∧ s < ∑ i, sharpCost s (-(t i)) := by
  let q := (sharpDen n u v)⁻¹
  let w := q / radialSharpDim n
  let x := w*u
  let y := w*(Real.sqrt ((n:ℝ)+1)*v)
  let m := w*(u+Real.sqrt ((n:ℝ)+1)*v)
  have hw : 0 < w := by unfold w q radialSharpDim; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hm : m = x+y := by unfold m x y; ring
  have hp' := sharp_pair_estimate (n:ℝ) w s u v (Nat.cast_nonneg _) hw hs hu hv hp
    (sharp_den_condition n u v (Nat.cast_nonneg _) hd)
  have hfinal : s < n*(sharpCost s x + sharpCost s (-x)) +
      (sharpCost s y + sharpCost s (-y)) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4+2*s+8*m by rw [hm];positivity)
    apply lt_of_lt_of_le hp'
    have htyp := sharp_pair_cost s x m hs hx (by rw [hm]; linarith)
    have hexc := sharp_pair_cost s y m hs hy (by rw [hm]; linarith)
    change n*radialWindow s x + radialWindow s y ≤ _
    linarith only [mul_le_mul_of_nonneg_left htyp (Nat.cast_nonneg n),hexc]
  intro t
  constructor
  · exact hfinal.trans_eq (sharp_total n q u v (sharpCost s)).symm
  · have h := sharp_total n q u v (fun z => sharpCost s (-z))
    change s < ∑ i, sharpCost s (-(radialSharpVector n q u v i))
    rw [h]
    change s < n*(sharpCost s (-x)+sharpCost s (-(-x))) +
      (sharpCost s (-y)+sharpCost s (-(-y)))
    rw [neg_neg,neg_neg,add_comm (sharpCost s (-x)),add_comm (sharpCost s (-y))]
    exact hfinal

/-- All sufficiently large even dimensions have zero-sum vectors
with the two full logarithmic constraints and the optimal limit. -/
theorem radial_window_attainment (p : ℕ → ℝ) (ell : ℝ) (hell : 0 ≤ ell)
    (he : Tendsto (fun n => (2-p n)*Real.log (radialSharpDim n)) atTop (𝓝 ell)) :
    ∃ t : (n : ℕ) → Option (Fin n) × Bool → ℝ,
      (∀ n, ∑ i, t n i = 0) ∧
      (∀ᶠ n in atTop, ∀ s : ℝ, 0 < s →
        s < ∑ i, sharpCost s (t n i) ∧ s < ∑ i, sharpCost s (-(t n i))) ∧
      Tendsto (fun n => ((∑ i, (radialSharpDim n * |t n i|)^(p n)) /
          radialSharpDim n)^(2/p n)) atTop (𝓝 (radialPhi (Real.exp (-ell/2)))) := by
  obtain ⟨u,v,hu,hv,hprofile,hlim⟩ := radial_sharp_vector_limit p ell hell he
  have hden := sharp_den_limit u v
  have hq := hden.inv₀ one_ne_zero
  rw [inv_one] at hq
  obtain ⟨hz,_,hm⟩ := hlim _ hq
  refine ⟨fun n => radialSharpVector n (sharpDen n u v)⁻¹ u v, hz, ?_, hm⟩
  filter_upwards [hden.eventually_const_lt zero_lt_one] with n hn
  exact sharp_both_signs n u v hu hv hprofile hn

end
end Frontier
#print axioms Frontier.sharp_pair_cost
#print axioms Frontier.sharp_both_signs
#print axioms Frontier.radial_window_attainment
