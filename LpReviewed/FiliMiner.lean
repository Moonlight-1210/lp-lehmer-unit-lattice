import RadialLehmer
import RadialLocalDegree

/-!
# The Lp Lehmer inequality from p = 2 to infinity

Take K = ℚ(a) for the absolute degree formulation. The statements hold
over every number field containing the element. The finite local weight
is e(v)f(v), and v a is the absolute value normalized by the ideal norm.
The endpoint is given as an explicit archimedean or finite witness.
-/

namespace Frontier
open NumberField Module

variable {K : Type} [Field K] [NumberField K]

theorem fili_miner_lp (a : K) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) (p : ℝ) (hp : 2 ≤ p) :
    Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ) *
      ((((∑ σ : K →ₐ[ℚ] ℂ, |Real.log ‖σ a‖| ^ p) +
          ∑ᶠ v : FinitePlace K, radialLocalDegree v *
            (|Real.log (v a)| / radialLocalDegree v) ^ p)
          / finrank ℚ K) ^ (1/p)) :=
  radial_lehmer_lp a hz ht radialLocalDegree radial_local_pos radial_local_le p hp

theorem fili_miner_infty (a : K) (hz : a ≠ 0)
    (ht : ∀ j : ℕ, 0 < j → a^j ≠ 1) :
    (∃ σ : K →ₐ[ℚ] ℂ, Real.sqrt (1/10) ≤ (finrank ℚ K : ℝ)*|Real.log ‖σ a‖|) ∨
    (∃ v : FinitePlace K, Real.sqrt (1/10) ≤
      (finrank ℚ K : ℝ) * (|Real.log (v a)| / radialLocalDegree v)) :=
  radial_lehmer_infty a hz ht radialLocalDegree radial_local_pos radial_local_le

end Frontier

#print axioms Frontier.fili_miner_lp
#print axioms Frontier.fili_miner_infty
