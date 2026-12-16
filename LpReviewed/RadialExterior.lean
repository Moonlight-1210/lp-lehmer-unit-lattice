import RadialList
import RadialDecay
import RadialPreserve
import RadialBlocks

/-!
# The exterior estimate with no analytic hypotheses

One finite quadrature, exact up to the degree of the test, suffices
for each test. The decay constant is independent of the quadrature.
-/

namespace Frontier
open Polynomial

theorem radial_exterior_estimate : RadialExteriorEstimate := by
  intro ι _ z hz f hf hsq s _
  let l := radialList z
  let R := Real.exp (-s)
  let A := Real.exp (radialCost z s)
  let B : Polynomial ℂ := (∏ i, (1 - C (z i ^ 2) * X)) * (∏ i, (1 - C (z i ^ 4) * X))
  have hb : f^2 = (B : PowerSeries ℂ) := hsq
  have hs : f^2 = radialAverageProd l := hsq.trans (radial_list_formula z).symm
  have hR : 0 < R := Real.exp_pos _
  have hA : 0 < A := Real.exp_pos _
  have scale : R * radialJoin (radialWeight R) l = A := radial_list_scale z hz s
  have zero : (0 : ℂ) ∈ radialSet R l := Or.inl (by rw [norm_zero]; exact hR.le)
  obtain ⟨M,hM⟩ := radial_set_bound R l
  refine ⟨radialLambda f, radialLambda_X_pow f, fun ε hε => ?_⟩
  obtain ⟨n,p,r,hn,hp,hd,hr,hrq,hbound⟩ :=
    radial_small_poly R hR l (radial_list_nonzero z hz) ε hε
  rw [scale] at hrq
  refine radial_blocks (radialLambda f) p n hn hp hd (A*(1+ε)) (by positivity) ?_
  intro g
  obtain ⟨D,hD,H⟩ := radial_decay _ M hM zero p B g r _ hr hrq hbound l.length
  refine ⟨D,hD,fun k => ?_⟩
  apply radial_preserve radialLambda radialLambda_X_pow l f hf hs
  intro v hv hmem y hy
  exact H v hv (fun x hx => Or.inr (hmem x hx)) y (hy.trans hb) k

end Frontier
#print axioms Frontier.radial_exterior_estimate
