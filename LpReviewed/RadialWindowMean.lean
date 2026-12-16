import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite second-moment comparison after splitting off large entries. -/
namespace Frontier
open Finset
noncomputable section

def radialQuadratic (a x : ℝ) : ℝ := (a+x)^2+(max (a-x) 0)^2

theorem radial_quadratic_tangent (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ∃ b : ℝ, ∀ x : ℝ, 0 ≤ x →
      radialQuadratic a x ≤ radialQuadratic a r + b*(x^2-r^2) := by
  by_cases h : r ≤ a
  · refine ⟨2,fun x hx => ?_⟩
    unfold radialQuadratic
    rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total x a with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h')]
      exact le_of_eq (by ring)
    · rw [max_eq_right (sub_nonpos.mpr h')]
      linarith only [sq_nonneg (a-x)]
  have hr' := ha.trans_lt (lt_of_not_ge h)
  have he : (a/r)*r = a := div_mul_cancel₀ a hr'.ne'
  refine ⟨1+a/r,fun x hx => ?_⟩
  unfold radialQuadratic
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  rcases le_total x a with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr h')]
    have hk : 0 ≤ 1-a/r := sub_nonneg.mpr ((div_le_one hr').mpr (le_of_not_ge h))
    have ht : x^2 ≤ a*r := by
      rw [sq]
      exact mul_le_mul h' (h'.trans (le_of_not_ge h)) hx ha
    linarith only [mul_nonneg hk (sub_nonneg.mpr ht),
      congrArg (fun y : ℝ => y*r) he, congrArg (fun y : ℝ => y*a) he]
  · rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [mul_nonneg (div_nonneg ha hr) (sq_nonneg (x-r)),
      congrArg (fun y : ℝ => y*r) he, congrArg (fun y : ℝ => y*x) he]

def radialWindowCost (a x : ℝ) : ℝ :=
  radialQuadratic a (2*x) + radialQuadratic a (4*x)

theorem radial_window_mean {ι : Type*} (I : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ I, 0 ≤ y i) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (he : ∑ i ∈ I, (y i)^2 = (I.card:ℝ)*u^2) :
    ∑ i ∈ I, radialWindowCost a (y i) ≤ (I.card:ℝ)*radialWindowCost a u := by
  obtain ⟨b,hb⟩ := radial_quadratic_tangent a (2*u) ha (by positivity)
  obtain ⟨c,hc⟩ := radial_quadratic_tangent a (4*u) ha (by positivity)
  have hpt (i : ι) (hi : i ∈ I) :
      radialWindowCost a (y i) ≤ radialWindowCost a u + (4*b+16*c)*((y i)^2-u^2) := by
    unfold radialWindowCost
    have hp := hy i hi
    linarith only [hb (2*y i) (by positivity),hc (4*y i) (by positivity)]
  refine (sum_le_sum hpt).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, he, sum_const, sum_const,
    nsmul_eq_mul,nsmul_eq_mul,sub_self,mul_zero,add_zero]

theorem radial_window_split {ι : Type*} (I : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ I, 0 ≤ y i) (a u v T : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hT : 0 < T) (he : ∑ i ∈ I, (if y i ≤ T then y i else 0)^2 = (I.card:ℝ)*u^2)
    (hv : ∑ i ∈ I, (y i)^2 = (I.card:ℝ)*(u^2+v^2)) :
    ∑ i ∈ I, radialWindowCost a (y i) ≤
      (I.card:ℝ)*(radialWindowCost a u + (20+12*a/T)*v^2) := by
  let z (i : ι) := if y i ≤ T then y i else 0
  have hz (i : ι) (hi : i ∈ I) : 0 ≤ z i := by
    unfold z
    split
    · exact hy i hi
    · exact le_rfl
  have hc := radial_window_mean I z hz a u ha hu he
  have hpt (i : ι) (hi : i ∈ I) :
      radialWindowCost a (y i) ≤ radialWindowCost a (z i) +
        (20+12*a/T)*((y i)^2-(z i)^2) := by
    unfold z
    split
    · simp
    · rename_i h
      have hi' := hy i hi
      have hle (k : ℝ) (hk : 0 ≤ k) : (max (a-k*y i) 0)^2 ≤ a^2 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) ha) _
      have hh : 12*a*y i ≤ 12*a/T*(y i)^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hT]
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h)
          (show 0 ≤ 12*a*y i by positivity)]
      unfold radialWindowCost radialQuadratic
      simp only [mul_zero,sub_zero,max_eq_left ha]
      linarith only [hh, hle 2 (by norm_num), hle 4 (by norm_num)]
  refine (sum_le_sum hpt).trans ?_
  change ∑ i ∈ I, z i ^ 2 = _ at he
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hv,he]
  linarith only [hc]

end
end Frontier

#print axioms Frontier.radial_quadratic_tangent
#print axioms Frontier.radial_window_mean
#print axioms Frontier.radial_window_split
