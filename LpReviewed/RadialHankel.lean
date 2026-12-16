import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Frontier
open Finset Matrix
variable {K : Type*} [Field K]

noncomputable def radialHankel (a : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => a (i.val + j.val)

/-- Kernel argument for the last nonzero principal Hankel determinant.
A first failed relation at k would make the matrix of size k+1 invertible. -/
theorem radial_hankel_last (a : ℕ → K) (n : ℕ)
    (hn : (radialHankel a n).det ≠ 0)
    (hlast : ∀ m, n < m → (radialHankel a m).det = 0) :
    ∃ c : Fin n → K, ∀ j : ℕ, a (j+n) = ∑ i : Fin n, a (j+i.val) * c i := by
  classical
  have hunit : IsUnit (radialHankel a n) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit
    (fun j : Fin n => a (j.val + n))
  let R (j : ℕ) := a (j+n) - ∑ i : Fin n, a (j+i.val) * c i
  have hzero (j : ℕ) (hj : j < n) : R j = 0 :=
    sub_eq_zero.mpr (congrFun hc ⟨j,hj⟩).symm
  refine ⟨c, fun j => sub_eq_zero.mp (show R j = 0 from ?_)⟩
  by_contra hbad
  have hex : ∃ k, R k ≠ 0 := ⟨j,hbad⟩
  let k := Nat.find hex
  have hk : R k ≠ 0 := Nat.find_spec hex
  have before (i : ℕ) (hi : i < k) : R i = 0 := not_not.mp (Nat.find_min hex hi)
  have hnk : n ≤ k := le_of_not_gt fun h => hk (hzero k h)
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (hlast (k+1) (by omega))
  let b (i : ℕ) := if h : i < k+1 then v ⟨i,h⟩ else 0
  have hb (i : Fin (k+1)) : b i.val = v i := by unfold b; rw [dif_pos i.isLt]
  have rows (r : ℕ) (hr : r ≤ k) :
      ∑ i ∈ range (k+1), a (r+i) * b i = 0 := by
    rw [Finset.sum_range]
    simp only [hb]
    exact congrFun he ⟨r,by omega⟩
  let S := (range (k+1)).filter fun i => b i ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    apply hv
    funext i
    by_contra hnz
    exact h ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, by rw [hb]; exact hnz⟩⟩
  let m := S.max' hS
  have hm := mem_filter.mp (show m ∈ S from S.max'_mem hS)
  have hmk : m ≤ k := Nat.le_of_lt_succ (mem_range.mp hm.1)
  have tail (i : ℕ) (hi : i ∈ range (k+1)) (hmi : m < i) : b i = 0 := by
    by_contra h
    exact (not_le.mpr hmi) (le_max' S i (mem_filter.mpr ⟨hi,h⟩))
  have hnm : n ≤ m := by
    by_contra! hmn
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hz : (fun i : Fin n => b i.val) = 0 := by
      apply hinj
      rw [Matrix.mulVec_zero]
      funext r
      change ∑ i : Fin n, a (r.val + i.val) * b i.val = 0
      rw [Fin.sum_univ_eq_sum_range (fun i => a (r.val + i) * b i)]
      refine Eq.trans (Finset.sum_subset (range_mono (show n ≤ k+1 by omega)) ?_)
        (rows r.val (by omega))
      intro i hi hni
      rw [tail i hi (by rw [mem_range] at hni; omega), mul_zero]
    exact hm.2 (congrFun hz ⟨m,hmn⟩)
  let l := k - m
  have conv : ∑ i ∈ range (k+1), R (l+i) * b i = 0 := by
    unfold R
    simp only [sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm (s := range (k+1)) (t := (univ : Finset (Fin n)))]
    have repr (r : ℕ) (hr : r ≤ n) :
        ∑ i ∈ range (k+1), a (l + i + r) * b i = 0 := by
      simp only [Nat.add_right_comm l _ r]
      exact rows (l+r) (by unfold l; omega)
    rw [repr n le_rfl]
    have factor (r : Fin n) :
        ∑ i ∈ range (k+1), a (l + i + r.val) * c r * b i = 0 := by
      simp only [mul_right_comm _ (c r) (b _), ← sum_mul,
        repr r.val r.isLt.le, zero_mul]
    simp only [factor, sum_const_zero, sub_zero]
  rw [sum_eq_single m] at conv
  · rw [show l+m = k by unfold l; omega] at conv
    exact (mul_ne_zero hk hm.2) conv
  · intro i hi him
    rcases lt_or_gt_of_ne him with h|h
    · rw [before (l+i) (by unfold l; omega), zero_mul]
    · rw [tail i hi h, mul_zero]
  · exact fun h => (h hm.1).elim

/-- Eventual vanishing of leading Hankel determinants yields a constant
coefficient linear recurrence starting at the first term, over any field. -/
theorem radial_hankel_recurrence (a : ℕ → K)
    (h : ∃ N, ∀ n ≥ N, (radialHankel a n).det = 0) :
    ∃ n, ∃ c : Fin n → K, ∀ j : ℕ, a (j+n) = ∑ i : Fin n, a (j+i.val) * c i := by
  classical
  obtain ⟨N,hN⟩ := h
  let S := (range (N+1)).filter fun i => (radialHankel a i).det ≠ 0
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, by rw [det_isEmpty]; exact one_ne_zero⟩⟩
  have hn := (mem_filter.mp (S.max'_mem hS)).2
  refine ⟨S.max' hS, radial_hankel_last a _ hn ?_⟩
  intro m hm
  by_cases hle : N ≤ m
  · exact hN m hle
  by_contra hne
  exact (not_le.mpr hm) (le_max' S m (mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩))

end Frontier

#print axioms Frontier.radial_hankel_last
#print axioms Frontier.radial_hankel_recurrence
