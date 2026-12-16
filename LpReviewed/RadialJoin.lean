import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Frontier
open Polynomial
noncomputable section

def radialSet (R : ℝ) (l : List ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ R ∨ ∃ b ∈ l, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) * b}

def radialJoin (w : ℂ → ℝ) (l : List ℂ) : ℝ := (l.map w).prod

def RadialChebInput (R : ℝ) (w : ℂ → ℝ) (b : ℂ) (n : ℕ) : Prop :=
  ∃ F : Polynomial ℂ, F.Monic ∧ F.natDegree = 2*n ∧
    (∀ z : ℂ, ‖z‖ = R ∨ ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ)*b) ∧ R ≤ ‖z‖) →
      ‖F.eval z‖ ≤ 2 * (w b * R)^n * ‖z‖^n) ∧
    ∀ z : ℂ, R ≤ ‖z‖ → ‖F.eval z‖ ≤ 2 * (w b)^n * ‖z‖^(2*n)

/-- Multiplicative construction of a single Laurent polynomial estimate
for a disk with any finite list of radial slits, allowing repetitions. -/
theorem radial_join (R : ℝ) (hR : 0 < R) (l : List ℂ) (w : ℂ → ℝ)
    (hw : ∀ b, 0 ≤ w b) (n : ℕ)
    (h : ∀ b ∈ l, RadialChebInput R w b n) :
    ∃ P : Polynomial ℂ, P.Monic ∧ P.natDegree = 2*n*l.length ∧
    (∀ z : ℂ, R ≤ ‖z‖ →
      ‖P.eval z‖ ≤ 2^l.length * (radialJoin w l)^n * ‖z‖^(2*n*l.length)) ∧
    ∀ z ∈ radialSet R l, R ≤ ‖z‖ →
      ‖z‖^n * ‖P.eval z‖ ≤
        2^l.length * (R * radialJoin w l)^n * ‖z‖^(2*n*l.length) := by
  induction l with
  | nil =>
    refine ⟨1, monic_one, by simp, ?_, ?_⟩
    · intro z _
      simp [radialJoin]
    · intro z hz hz'
      have he : ‖z‖ ≤ R := by simpa [radialSet] using hz
      simp [radialJoin, le_antisymm he hz']
  | cons b l ih =>
    obtain ⟨P,hp,dp,up,vp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨F,hf,df,uf,vf⟩ := h b (by simp)
    have hw' : radialJoin w (b :: l) = w b * radialJoin w l := by simp [radialJoin]
    have hd : 2*n*(b::l).length = 2*n + 2*n*l.length := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    refine ⟨F * P,hf.mul hp,?_,?_,?_⟩
    · rw [natDegree_mul hf.ne_zero hp.ne_zero, df,dp,hd]
    · intro z hz
      rw [eval_mul,norm_mul,hd,hw',List.length_cons,pow_succ,pow_add,mul_pow]
      refine (mul_le_mul (vf z hz) (up z hz) (norm_nonneg _) (by have := hw b; positivity)).trans ?_
      exact le_of_eq (by ring)
    · intro z hzs hz
      rw [eval_mul,norm_mul,hd,hw',List.length_cons,pow_succ,pow_add]
      have hh : ‖z‖ = R ∨ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ)*b) ∨ z ∈ radialSet R l := by
        rcases hzs with hle|⟨x,hx,ht⟩
        · exact Or.inl (le_antisymm hle hz)
        rcases List.mem_cons.mp hx with he|htail
        · subst x
          exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (Or.inr ⟨x,htail,ht⟩))
      rcases or_assoc.symm.mp hh with h1|h2
      · have hb := uf z (h1.imp_right fun ht => ⟨ht,hz⟩)
        have ht := mul_le_mul hb (up z hz) (norm_nonneg _) (by have := hw b; positivity)
        refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖z‖^n)).trans ?_
        rw [show 2*n = n+n by omega, pow_add]
        simp only [mul_pow]
        exact le_of_eq (by ring)
      · rw [← mul_assoc, mul_comm (‖z‖^n), mul_assoc]
        have ht := mul_le_mul (vf z hz) (vp z h2 hz) (by positivity) (by have := hw b; positivity)
        refine ht.trans ?_
        simp only [mul_pow]
        exact le_of_eq (by ring)

theorem radial_laurent (R : ℝ) (hR : 0 < R) (l : List ℂ) (w : ℂ → ℝ)
    (hw : ∀ b, 0 ≤ w b) (n : ℕ)
    (h : ∀ b ∈ l, RadialChebInput R w b n) :
    ∃ H : Polynomial ℂ, H.Monic ∧ H.natDegree = n + 2*n*l.length ∧
    ∀ z ∈ radialSet R l, R ≤ ‖z‖ →
      ‖H.eval z‖ ≤ 2^l.length * (R * radialJoin w l)^n * ‖z‖^(2*n*l.length) := by
  obtain ⟨P,hp,dp,_,vp⟩ := radial_join R hR l w hw n h
  refine ⟨X^n * P, (monic_X_pow n).mul hp, ?_, ?_⟩
  · rw [natDegree_mul (monic_X_pow n).ne_zero hp.ne_zero, natDegree_X_pow, dp]
  · intro z hz hr
    rw [eval_mul,eval_pow,eval_X,norm_mul,norm_pow]
    exact vp z hz hr

end
end Frontier
#print axioms Frontier.radial_join
#print axioms Frontier.radial_laurent
