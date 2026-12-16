import RadialSize
import RadialScale
import RadialBridge
import RadialAverage
import RadialTruncate

namespace Frontier
open Polynomial Finset
noncomputable section

/-- A monic polynomial beating any prescribed factor above the product
of the individual scales. All its values on the whole disk and all slits
obey the same strict bound, with a uniform margin. -/
theorem radial_small_poly (R : ℝ) (hR : 0 < R) (l : List ℂ) (hl : ∀ b ∈ l, b ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (P : Polynomial ℂ) (r : ℝ), 0 < n ∧ P.Monic ∧ P.natDegree = n ∧
      0 ≤ r ∧ r < (R*radialJoin (radialWeight R) l*(1+ε))^n ∧
      ∀ z ∈ radialSet R l, ‖P.eval z‖ ≤ r := by
  obtain ⟨n,hn,hsmall⟩ := radial_loss l.length ε hε
  let D := 2*n*l.length
  let A := R * radialJoin (radialWeight R) l
  let M : ℝ := 2^l.length * A^n
  have hA : 0 < A := radial_weight_pos R hR l
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨H,hH,hd,hb⟩ := radial_raw_laurent R hR l hl n hn
  obtain ⟨P,hP,hp,he⟩ := radial_truncate H n D hH hd R M hR hM.le (radialSet R l)
    (fun z hz => hb z (Or.inl hz.le) hz.ge) hb
  refine ⟨n,P,((D:ℝ)+1)*M,hn,hP,hp,by positivity,?_,he⟩
  rw [mul_pow]
  exact lt_of_eq_of_lt (show ((D:ℝ)+1)*M = A^n * (((D:ℝ)+1)*2^l.length) by
    unfold M; ring) (mul_lt_mul_of_pos_left hsmall (pow_pos hA _))

variable {ι : Type} [Fintype ι]

def radialList (z : ι → ℂ) : List ℂ :=
  (univ.toList.map fun i => z i ^ 2) ++ (univ.toList.map fun i => z i ^ 4)

theorem radial_list_nonzero (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∀ b ∈ radialList z, b ≠ 0 := by
  intro b hb
  rcases List.mem_append.mp hb with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact pow_ne_zero _ (hz i)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact pow_ne_zero _ (hz i)

theorem radial_list_formula (z : ι → ℂ) :
    radialAverageProd (radialList z) =
      (((∏ i, (1 - C (z i ^ 2) * X)) * (∏ i, (1 - C (z i ^ 4) * X)) :
        Polynomial ℂ) : PowerSeries ℂ) := by
  unfold radialAverageProd radialList
  rw [List.map_append,List.prod_append,List.map_map,List.map_map,
    Finset.prod_map_toList,Finset.prod_map_toList]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,_root_.map_mul,
    _root_.map_prod,_root_.map_prod]
  simp only [Function.comp_apply, _root_.map_sub, _root_.map_one, _root_.map_mul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

theorem radial_list_scale (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℝ) :
    Real.exp (-s) * radialJoin (radialWeight (Real.exp (-s))) (radialList z) =
      Real.exp (radialCost z s) := by
  unfold radialJoin radialList radialCost
  rw [List.map_append,List.prod_append,List.map_map,List.map_map,
    Finset.prod_map_toList,Finset.prod_map_toList,Real.exp_add,Real.exp_sum,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, radialWeight, radial_scale_pow_exp s (z i) (hz i),
    Nat.cast_ofNat, Real.exp_add]

end
end Frontier

#print axioms Frontier.radial_small_poly
#print axioms Frontier.radial_list_nonzero
#print axioms Frontier.radial_list_formula
#print axioms Frontier.radial_list_scale
