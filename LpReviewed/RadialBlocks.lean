import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# From one monic polynomial to all degrees

Group indices into blocks of length n. The remainder monomials have
bounded degree, so their constants can be absorbed uniformly.
-/

namespace Frontier
open Polynomial Finset

theorem radial_blocks (Λ : Polynomial ℂ →ₗ[ℂ] ℂ) (p : Polynomial ℂ) (n : ℕ)
    (hn : 0 < n) (hp : p.Monic) (hd : p.natDegree = n) (A : ℝ) (hA : 0 < A)
    (hb : ∀ g : Polynomial ℂ, ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, ‖Λ (p^k * g)‖ ≤ C * (A^n)^k) :
    ∃ (C : ℝ) (Q : ℕ → Polynomial ℂ), 0 < C ∧
      (∀ j : ℕ, (Q j).Monic ∧ (Q j).natDegree = j) ∧
      ∀ i j : ℕ, ‖Λ (Q i * Q j)‖ ≤ C * A^(i+j) := by
  classical
  choose B hB hbound using hb
  let D (r : ℕ) := B (X ^ r) / A ^ r
  have hD (r : ℕ) : 0 ≤ D r := (div_pos (hB _) (pow_pos hA r)).le
  let C := (∑ r ∈ range (2*n), D r) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hD i) zero_lt_one
  have hle (r : ℕ) (hr : r < 2*n) : B (X ^ r) ≤ C * A ^ r := by
    apply (div_le_iff₀ (pow_pos hA r)).mp
    have h : D r ≤ ∑ u ∈ range (2*n), D u :=
      single_le_sum (f := D) (fun i _ => hD i) (mem_range.mpr hr)
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  let Q (j : ℕ) := p^(j/n) * X^(j%n)
  refine ⟨C,Q,hC,?_,?_⟩
  · intro j
    refine ⟨(hp.pow _).mul (monic_X_pow _),?_⟩
    unfold Q
    rw [(hp.pow _).natDegree_mul (monic_X_pow _), hp.natDegree_pow,
      hd, natDegree_X_pow, Nat.mul_comm (j/n) n, Nat.div_add_mod]
  · intro i j
    let r := i%n + j%n
    let k := i/n + j/n
    have hr : r < 2*n := by
      have hi := Nat.mod_lt i hn
      have hj := Nat.mod_lt j hn
      unfold r
      omega
    have hdeg : r + n*k = i+j := by
      unfold r k
      rw [Nat.mul_add]
      have hi := Nat.div_add_mod i n
      have hj := Nat.div_add_mod j n
      omega
    have hprod : Q i * Q j = p^k * X^r := by
      unfold Q k r
      rw [pow_add,pow_add]
      ac_rfl
    rw [hprod]
    calc
      _ ≤ B (X^r) * (A^n)^k := hbound _ _
      _ ≤ C * A^r * (A^n)^k :=
        mul_le_mul_of_nonneg_right (hle r hr) (pow_pos (pow_pos hA n) k).le
      _ = C * A^(i+j) := by rw [mul_assoc, ← pow_mul, ← pow_add, hdeg]

end Frontier

#print axioms Frontier.radial_blocks
