import RadialJoin
import RadialCheb
import RadialGrowth

namespace Frontier
open Polynomial Filter
open scoped Topology
noncomputable section

def radialWeight (R : ℝ) (b : ℂ) : ℝ := radialScale R b / R

theorem radial_set_bound (R : ℝ) (l : List ℂ) :
    ∃ M : ℝ, ∀ z ∈ radialSet R l, ‖z‖ ≤ M := by
  induction l with
  | nil =>
    exact ⟨R, fun z h => by simpa only [radialSet, Set.mem_ofPred_eq,
      List.not_mem_nil, false_and, exists_const, or_false] using h⟩
  | cons b l ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨max M ‖b‖, fun z h => ?_⟩
    rcases h with hle|⟨x,hx,t,ht,ht',rfl⟩
    · exact le_max_of_le_left (hM z (Or.inl hle))
    rcases List.mem_cons.mp hx with rfl|hm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      exact le_max_of_le_right (mul_le_of_le_one_left (norm_nonneg _) ht')
    · exact le_max_of_le_left (hM _ (Or.inr ⟨x,hm,t,ht,ht',rfl⟩))

/-- The degree-linear loss from discarding negative powers is harmless. -/
theorem radial_loss (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (((2*n*m : ℕ) : ℝ)+1) * 2^m < (1+ε)^n := by
  let x := (1+ε)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ht := (tendsto_self_mul_const_pow_of_lt_one hx.le hx1).mul_const
    ((2*(m:ℝ)+1) * 2^m)
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  let n := N+1
  have hn : 0 < n := Nat.succ_pos N
  refine ⟨n, hn, ?_⟩
  have h := hN n (Nat.le_succ N)
  have hpos : 0 < (1+ε)^n := by positivity
  calc
    _ ≤ (n:ℝ)*((2*(m:ℝ)+1)*2^m) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have nh : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    _ < _ := by
      rw [← div_lt_one hpos, div_eq_mul_inv, ← inv_pow, mul_right_comm]
      exact h

theorem radial_weight_pos (R : ℝ) (hR : 0 < R) (l : List ℂ) :
    0 < R * radialJoin (radialWeight R) l := by
  refine mul_pos hR ?_
  induction l with
  | nil => simp [radialJoin]
  | cons b l ih =>
    change 0 < radialWeight R b * radialJoin (radialWeight R) l
    exact mul_pos (div_pos (radial_scale_pos R b hR) hR) ih

theorem radial_raw_laurent (R : ℝ) (hR : 0 < R) (l : List ℂ) (hl : ∀ b ∈ l, b ≠ 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ H : Polynomial ℂ, H.Monic ∧ H.natDegree = n + 2*n*l.length ∧
    ∀ z ∈ radialSet R l, R ≤ ‖z‖ →
      ‖H.eval z‖ ≤ 2^l.length * (R * radialJoin (radialWeight R) l)^n * ‖z‖^(2*n*l.length) := by
  apply radial_laurent R hR l (radialWeight R)
    (fun b => (div_pos (radial_scale_pos R b hR) hR).le)
  intro b hb
  unfold RadialChebInput radialWeight
  rw [div_mul_cancel₀ _ hR.ne']
  exact radial_cheb R b hR (hl b hb) n hn

end
end Frontier

#print axioms Frontier.radial_set_bound
#print axioms Frontier.radial_loss
#print axioms Frontier.radial_weight_pos
#print axioms Frontier.radial_raw_laurent
