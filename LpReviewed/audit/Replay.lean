import Lean.CoreM
import Lean.Replay

/- A separate, optional cross-check with Lean's kernel replay API.
   Run in the build directory with the project's module names as arguments.
   The environment used for replay contains only external imports. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let localNames := args.map String.toName
  unless localNames.length == 62 && localNames.eraseDups.length == 62 do
    throw <| IO.userError "Expected 62 distinct project modules"
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in localNames do
    let path : System.FilePath := mod.toString ++ ".olean"
    if (← (OLeanLevel.server.adjustFileName path).pathExists) then
      throw <| IO.userError "Expected legacy single-part project modules"
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw <| IO.userError "No module data"
    for imp in data.imports do
      unless localNames.contains imp.module do
        if !(imp.module.getRoot == `Mathlib || imp.module.getRoot == `Init) then
          throw <| IO.userError s!"Unexpected import {imp.module}"
        if !(imports.any (·.module == imp.module)) then
          imports := imports.push imp
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString == "_private.RadialCheb.0.Frontier.chRec._unsafe_rec" do
          throw <| IO.userError s!"Unsupported declaration {ci.name}"
        IO.println s!"Excluded compiler helper {ci.name}"
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom {ci.name}"
      decls := decls.insert ci.name ci
  let base ← importModules imports {} 0
  IO.println s!"Replaying {decls.size} declaration names from {args.length} modules"
  for target in [`Frontier.radial_sqrt_one_four, `Frontier.radial_sqrt_series, `Frontier.radial_sqrt_polynomial, `Frontier.radial_square_expand, `Frontier.radial_square_zero, `Frontier.radial_square_two, `Frontier.radial_square_lift, `Frontier.radial_square_four, `Frontier.radial_square_four_of_comp, `Frontier.radial_square_product, `Frontier.radial_fourth_product, `Frontier.radial_unmatched, `Frontier.radial_simple_zero, `Frontier.radial_nonsquare, `Frontier.radial_hankel_last, `Frontier.radial_hankel_recurrence, `Frontier.radial_hankel_rational, `Frontier.radial_factorial_decay, `Frontier.radial_hankel_integrality, `Frontier.radial_hankel_rational_shift, `Frontier.radial_hankel_growth, `Frontier.radial_det_entries, `Frontier.radial_det_change_basis, `Frontier.radial_hankel_growth_basis, `Frontier.radial_hankel_growth_monic, `Frontier.radial_raw, `Frontier.radial_moment, `Frontier.radial_rms, `Frontier.radial_abs_sum, `Frontier.radial_interpolate, `Frontier.radial_product, `Frontier.radial_outer, `Frontier.radial_outer_product, `Frontier.radial_lift, `Frontier.radial_lp, `Frontier.radial_slit, `Frontier.radial_slit_strict, `Frontier.radial_slit_sum, `Frontier.radial_slit_sum_strict, `Frontier.radial_relative_moment, `Frontier.radial_relative_rms, `Frontier.radial_lp_of_slits, `Frontier.radial_finite_place, `Frontier.radial_positive_constant, `Frontier.radial_integral_germ, `Frontier.radial_from_exterior, `Frontier.radial_reduced, `Frontier.radial_orbit_polynomial, `Frontier.radial_orbit_sum, `Frontier.radial_orbit_exists, `Frontier.radial_tower, `Frontier.radial_square_energy, `Frontier.radial_drop_degree, `Frontier.radial_descent, `Frontier.radial_unit_conditional, `Frontier.radial_unit_lp_conditional, `Frontier.radial_join, `Frontier.radial_laurent, `Frontier.radial_circle_inside, `Frontier.radial_circle_coeff, `Frontier.radial_circle_outside, `Frontier.radial_exterior, `Frontier.radial_scale_ge, `Frontier.radial_scale_pos, `Frontier.radial_cheb_inner, `Frontier.radial_cheb, `Frontier.radial_set_bound, `Frontier.radial_loss, `Frontier.radial_weight_pos, `Frontier.radial_raw_laurent, `Frontier.radial_scale_exp, `Frontier.radial_scale_pow_exp, `Frontier.radial_average, `Frontier.radial_remainder, `Frontier.radial_quotient, `Frontier.radial_truncate, `Frontier.radial_small_poly, `Frontier.radial_list_nonzero, `Frontier.radial_list_formula, `Frontier.radial_list_scale, `Frontier.radialLambda_X_pow, `Frontier.radialLambda_sum, `Frontier.radial_decay, `Frontier.radial_arc_coeff, `Frontier.radial_arc_constant, `Frontier.radial_arc_square, `Frontier.radial_arc_moment, `Frontier.radial_arc_scaled, `Frontier.radial_preserve, `Frontier.radial_blocks, `Frontier.radial_exterior_estimate, `Frontier.radial_unit, `Frontier.radial_unit_lp, `Frontier.radial_unit_infty, `Frontier.radial_pair_energy, `Frontier.radial_pair_unit, `Frontier.radial_arch_places, `Frontier.radial_bertrand_compare, `Frontier.radial_bertrand, `Frontier.bertrand_vector_zero_iff, `Frontier.bertrand_lengths_nonempty, `Frontier.bertrand_length_gt, `Frontier.radial_bertrand_minimum, `Frontier.radial_finite_support, `Frontier.radial_finite_pole, `Frontier.radial_finite_gap, `Frontier.radial_log_two, `Frontier.radialLp_of_large_place, `Frontier.radialLp_of_unit, `Frontier.radial_lehmer_lp, `Frontier.radial_lehmer_infty, `Frontier.radial_local_pos, `Frontier.radial_local_le, `Frontier.fili_miner_lp, `Frontier.fili_miner_infty, `Frontier.paired_radial_unit_lp, `Frontier.paired_radial_unit_infty, `Frontier.paired_fili_miner_lp, `Frontier.paired_fili_miner_infty, `Frontier.radial_all_scales, `Frontier.radial_envelope_first, `Frontier.radial_envelope_second, `Frontier.radial_unit_envelopes, `Frontier.radial_unit_stability, `Frontier.radial_joint_limit, `Frontier.radial_joint_square, `Frontier.radial_joint_square_limit, `Frontier.radial_joint_liminf, `Frontier.radial_unit_joint_limit, `Frontier.window_lp_nonneg, `Frontier.window_arch_power, `Frontier.window_nonunit_power, `Frontier.window_attach, `Frontier.window_easy, `Frontier.radial_window_power, `Frontier.radial_quadratic_tangent, `Frontier.radial_window_mean, `Frontier.radial_window_split, `Frontier.radial_window_budget, `Frontier.radial_window_unit, `Frontier.radial_window_first, `Frontier.radial_window_second, `Frontier.radial_window_of_bounds, `Frontier.radial_window, `Frontier.radial_window_finite, `Frontier.radial_window_unit_finite, `Frontier.radial_phi_le, `Frontier.radial_phi_nonneg, `Frontier.radial_window_phi, `Frontier.radial_window_places, `Frontier.radial_window_transfer_eventually, `Frontier.radial_window_transfer, `Frontier.radial_window_limits, `Frontier.fili_miner_window, `Frontier.paired_radius_product, `Frontier.phi_full, `Frontier.fili_miner_window_full, `Frontier.sharp_slit_lower, `Frontier.radial_sharp_lower_finite, `Frontier.radial_sharp_lower, `Frontier.radial_sharp_profile, `Frontier.sharp_pair_estimate, `Frontier.radial_sharp_limit, `Frontier.radial_sharp_limit_exists, `Frontier.radial_sharp_dim_card, `Frontier.radial_sharp_dim_tendsto, `Frontier.radial_sharp_vector_sum, `Frontier.radial_sharp_vector_moment, `Frontier.radial_sharp_vector_limit, `Frontier.sharp_den_limit, `Frontier.sharp_den_condition, `Frontier.sharp_pair_cost, `Frontier.sharp_both_signs, `Frontier.radial_window_attainment, `Frontier.radial_log_slit_eq, `Frontier.radial_log_double, `Frontier.radial_log_descent, `Frontier.radial_unit_log_admissible] do
    unless decls.contains target && (base.toKernelEnv.find? target).isNone do
      throw <| IO.userError s!"Missing or preloaded declaration {target}"
  let result ← base.replay decls
  for (name, ci) in decls do
    let some actual := result.toKernelEnv.find? name
      | throw <| IO.userError s!"Replay omitted {name}"
    unless actual.type == ci.type do
      throw <| IO.userError s!"Unexpected type for {name}"
  IO.println "PASS: project declarations replayed over external imports"
