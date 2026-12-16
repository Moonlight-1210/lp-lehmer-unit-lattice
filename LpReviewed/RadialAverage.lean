import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Frontier
open Finset PowerSeries

noncomputable section

def radialAverageProd (l : List ℂ) : PowerSeries ℂ :=
  (l.map (fun x => 1 - C x * X)).prod

def RadialArcData (n : ℕ) : Prop :=
  ∃ t : Fin (2*n+1) → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
    ∀ b : ℂ, ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧
      g^2 * (1 - C b * X) = 1 ∧
      ∀ k : ℕ, k ≤ n →
        (∑ j, ((t j : ℂ) * b)^k) = ((2*n+1 : ℕ) : ℂ) * coeff k g

private def averageTests (l : List ℂ) (n : ℕ) (g : PowerSeries ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (v : ι → List ℂ) (h : ι → PowerSeries ℂ),
      (∀ i, (v i).length = l.length) ∧
      (∀ i, ∀ z ∈ v i, ∃ b ∈ l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) * b) ∧
      (∀ i, h i * radialAverageProd (v i) = 1) ∧
      ∀ k : ℕ, k ≤ n → coeff k (∑ i, h i) = (Fintype.card ι : ℂ) * coeff k g

private theorem avg_mul {n : ℕ} {x y x' y' : PowerSeries ℂ} {u v : ℂ}
    (hx : ∀ k : ℕ, k ≤ n → coeff k x = u * coeff k x')
    (hy : ∀ k : ℕ, k ≤ n → coeff k y = v * coeff k y') :
    ∀ k : ℕ, k ≤ n → coeff k (x * y) = (u * v) * coeff k (x' * y') := by
  intro k hk
  rw [coeff_mul, coeff_mul, mul_sum]
  refine sum_congr rfl ?_
  intro p hp
  have eq := mem_antidiagonal.mp hp
  rw [hx _ (by omega), hy _ (by omega)]
  ring

private theorem avg_resolvent (c : ℂ) :
    PowerSeries.mk (fun j => c^j) * (1 - C c * X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  apply PowerSeries.ext
  intro k
  rw [map_sub, coeff_mk, coeff_one]
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero, sub_zero,
      pow_zero, if_pos rfl]
  | succ k =>
    rw [coeff_succ_mul_X, coeff_mul_C, coeff_mk, pow_succ, sub_self, if_neg k.succ_ne_zero]

private theorem avg_prod_cons (b : ℂ) (l : List ℂ) :
    radialAverageProd (b :: l) = (1 - C b * X) * radialAverageProd l := by
  simp only [radialAverageProd, List.map_cons, List.prod_cons]

private theorem avg_reciprocal (l : List ℂ) (n : ℕ) (arc : RadialArcData n) :
    ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧ g^2 * radialAverageProd l = 1 ∧
      averageTests l n g := by
  induction l with
  | nil =>
    refine ⟨1, map_one _, by simp [radialAverageProd], Unit, inferInstance, inferInstance,
      fun _ => [], fun _ => 1, fun _ => rfl, ?_, ?_, ?_⟩
    · simp
    · simp [radialAverageProd]
    · intro k _
      simp
  | cons b l ih =>
    obtain ⟨g,hg,he,ι,Hι,hι,v,h,hlen,hv,hm,havg⟩ := ih
    obtain ⟨t,ht,hs⟩ := arc
    obtain ⟨y,hy,hy2,hyavg⟩ := hs b
    let w (j : Fin (2*n+1)) := (t j : ℂ) * b
    let z (j : Fin (2*n+1)) : PowerSeries ℂ := PowerSeries.mk fun k => w j ^ k
    have hza (k : ℕ) (hk : k ≤ n) :
        coeff k (∑ j, z j) = ((2*n+1 : ℕ) : ℂ) * coeff k y := by
      simp only [map_sum, z, coeff_mk]
      exact hyavg k hk
    refine ⟨y * g, by rw [map_mul, hy, hg, one_mul], ?_, Fin (2*n+1) × ι,
      inferInstance, inferInstance, fun i => w i.1 :: v i.2, fun i => z i.1 * h i.2, ?_, ?_, ?_, ?_⟩
    · rw [avg_prod_cons, mul_pow, mul_mul_mul_comm, hy2, he, one_mul]
    · intro i
      rw [List.length_cons, List.length_cons, hlen]
    · intro i a ha
      rcases List.mem_cons.mp ha with hd|hd
      · exact ⟨b, List.mem_cons_self, t i.1, (ht i.1).1, (ht i.1).2, hd⟩
      · obtain ⟨b',hb',r,hr,hr',hr''⟩ := hv i.2 a hd
        exact ⟨b', List.mem_cons_of_mem _ hb', r, hr, hr', hr''⟩
    · intro i
      rw [avg_prod_cons, mul_mul_mul_comm, hm, mul_one]
      exact avg_resolvent (w i.1)
    · intro k hk
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
      have ha := avg_mul hza havg k hk
      rw [sum_mul] at ha
      simp only [mul_sum] at ha
      exact ha

/-- The choice of the branch with value 1 at the origin converts a
product of inverse square roots into the square root itself. -/
theorem radial_average (l : List ℂ) (n : ℕ) (f : PowerSeries ℂ)
    (hf : constantCoeff f = 1) (hsq : f^2 = radialAverageProd l)
    (arc : RadialArcData n) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (v : ι → List ℂ) (h : ι → PowerSeries ℂ),
      (∀ i, (v i).length = l.length) ∧
      (∀ i, ∀ z ∈ v i, ∃ b ∈ l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) * b) ∧
      (∀ i, h i * radialAverageProd (v i) = f^2) ∧
      ∀ k : ℕ, k ≤ n → (∑ i, coeff k (h i)) = (Fintype.card ι : ℂ) * coeff k f := by
  obtain ⟨g,hg,he,ι,Hι,hι,v,h,hlen,hv,hm,havg⟩ := avg_reciprocal l n arc
  have hfg : f * g = 1 := by
    have hone : (f * g)^2 = 1 := by rw [mul_pow, hsq, mul_comm, he]
    rcases sq_eq_one_iff.mp hone with h1 | h1
    · exact h1
    · have hfalse := congrArg constantCoeff h1
      rw [map_mul,hf,hg,map_neg,map_one,one_mul] at hfalse
      norm_num at hfalse
  have hfg' : f^2 * g = f := by rw [sq,mul_assoc,hfg,mul_one]
  refine ⟨ι, Hι, hι, v, fun i => f^2 * h i, hlen, hv, ?_, ?_⟩
  · intro i
    rw [mul_assoc,hm,mul_one]
  · intro k hk
    have hfac (m : ℕ) (_ : m ≤ n) : coeff m (f^2) = 1 * coeff m (f^2) :=
      (one_mul _).symm
    have hs := avg_mul hfac havg k hk
    rw [hfg', one_mul, mul_sum, map_sum] at hs
    exact hs

end
end Frontier

#print axioms Frontier.radial_average
