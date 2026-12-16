import RadialSharpEstimate
import RadialSharpLimit

namespace Frontier
open Filter
open scoped Topology

noncomputable def sharpDen (n u v : ℝ) : ℝ :=
  (n/(n+1))^2 - (1+u)/(n+1) - v/Real.sqrt (n+1)

theorem sharp_den_limit (u v : ℝ) :
    Tendsto (fun n : ℕ => sharpDen n u v) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (by intro n; linarith) tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have hr : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
    rw [sub_zero] at h
    apply h.congr
    intro n
    field_simp
    ring
  simpa only [sharpDen,Function.comp_def,one_pow,sub_zero] using!
    (((hr.pow 2).sub ((tendsto_const_nhds (x := (1+u))).div_atTop ht)).sub
      ((tendsto_const_nhds (x := v)).div_atTop hs))

theorem sharp_den_condition (n u v : ℝ) (hn : 0 ≤ n) (hd : 0 < sharpDen n u v) :
    let w := (sharpDen n u v)⁻¹ / (2*(n+1))
    1 + 2*w*(u+Real.sqrt (n+1)*v) < 2*(n/(n+1))*n*w := by
  intro w
  have ha : 0 < n+1 := by positivity
  have hv : v / Real.sqrt (n+1) = Real.sqrt (n+1)*v/(n+1) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr ha).ne' ha.ne']
    linear_combination -v * Real.sq_sqrt ha.le
  have hh : sharpDen n u v * (n+1)^2 =
      n^2 - (1+u)*(n+1) - Real.sqrt (n+1)*v*(n+1) := by
    unfold sharpDen
    rw [hv]
    field_simp
  unfold w
  field_simp
  linarith only [hh,ha]

end Frontier
#print axioms Frontier.sharp_den_limit
#print axioms Frontier.sharp_den_condition
