"""Recompile all supplied proofs from source with the installed external dependencies."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib, os, re, subprocess, sys, tempfile
ROOT = Path(__file__).resolve().parent
ORDER = "RadialRoot RadialSquare RadialNonsquare RadialHankel RadialRational RadialGrowth RadialMoment RadialSlit RadialRelative RadialFinal RadialBridge RadialOrbit RadialTower RadialAbsolute RadialJoin RadialCircle RadialCheb RadialSize RadialScale RadialAverage RadialTruncate RadialList RadialDecay RadialArcsine RadialPreserve RadialBlocks RadialExterior RadialTheorem RadialPair RadialPairUnit RadialBertrand RadialBertrandMinimum RadialFinite RadialWeighted RadialLehmer RadialLocalDegree FiliMiner PairedFili RadialAllScales RadialEnvelope RadialEnvelopeUnit RadialJointLimit RadialWindowPlace RadialWindowPower RadialWindowMean RadialWindowUnit RadialWindow RadialWindowFinite RadialWindowPhi RadialWindowBound RadialWindowTransfer RadialWindowLimits FiliMinerWindow RadialWindowCritical RadialSharpSlit RadialSharpLower RadialSharpProfile RadialSharpEstimate RadialSharpLimit RadialSharpDilation RadialSharpAdmissible RadialLogDescent".split()
LEAN = os.environ.get("LEAN_EXE", "lean")
CHECKS = {
  "RadialRoot": [
    "radial_sqrt_one_four",
    "radial_sqrt_series",
    "radial_sqrt_polynomial"
  ],
  "RadialSquare": [
    "radial_square_expand",
    "radial_square_zero",
    "radial_square_two",
    "radial_square_lift",
    "radial_square_four",
    "radial_square_four_of_comp",
    "radial_square_product",
    "radial_fourth_product"
  ],
  "RadialNonsquare": [
    "radial_unmatched",
    "radial_simple_zero",
    "radial_nonsquare"
  ],
  "RadialHankel": [
    "radial_hankel_last",
    "radial_hankel_recurrence"
  ],
  "RadialRational": [
    "radial_hankel_rational"
  ],
  "RadialGrowth": [
    "radial_factorial_decay",
    "radial_hankel_integrality",
    "radial_hankel_rational_shift",
    "radial_hankel_growth",
    "radial_det_entries",
    "radial_det_change_basis",
    "radial_hankel_growth_basis",
    "radial_hankel_growth_monic"
  ],
  "RadialMoment": [
    "radial_raw",
    "radial_moment",
    "radial_rms",
    "radial_abs_sum",
    "radial_interpolate",
    "radial_product",
    "radial_outer",
    "radial_outer_product",
    "radial_lift",
    "radial_lp"
  ],
  "RadialSlit": [
    "radial_slit",
    "radial_slit_strict",
    "radial_slit_sum",
    "radial_slit_sum_strict"
  ],
  "RadialRelative": [
    "radial_relative_moment",
    "radial_relative_rms"
  ],
  "RadialFinal": [
    "radial_lp_of_slits",
    "radial_finite_place",
    "radial_positive_constant"
  ],
  "RadialBridge": [
    "radial_integral_germ",
    "radial_from_exterior",
    "radial_reduced"
  ],
  "RadialOrbit": [
    "radial_orbit_polynomial",
    "radial_orbit_sum",
    "radial_orbit_exists"
  ],
  "RadialTower": [
    "radial_tower",
    "radial_square_energy",
    "radial_drop_degree",
    "radial_descent"
  ],
  "RadialAbsolute": [
    "radial_unit_conditional",
    "radial_unit_lp_conditional"
  ],
  "RadialJoin": [
    "radial_join",
    "radial_laurent"
  ],
  "RadialCircle": [
    "radial_circle_inside",
    "radial_circle_coeff",
    "radial_circle_outside",
    "radial_exterior"
  ],
  "RadialCheb": [
    "radial_scale_ge",
    "radial_scale_pos",
    "radial_cheb_inner",
    "radial_cheb"
  ],
  "RadialSize": [
    "radial_set_bound",
    "radial_loss",
    "radial_weight_pos",
    "radial_raw_laurent"
  ],
  "RadialScale": [
    "radial_scale_exp",
    "radial_scale_pow_exp"
  ],
  "RadialAverage": [
    "radial_average"
  ],
  "RadialTruncate": [
    "radial_remainder",
    "radial_quotient",
    "radial_truncate"
  ],
  "RadialList": [
    "radial_small_poly",
    "radial_list_nonzero",
    "radial_list_formula",
    "radial_list_scale"
  ],
  "RadialDecay": [
    "radialLambda_X_pow",
    "radialLambda_sum",
    "radial_decay"
  ],
  "RadialArcsine": [
    "radial_arc_coeff",
    "radial_arc_constant",
    "radial_arc_square",
    "radial_arc_moment",
    "radial_arc_scaled"
  ],
  "RadialPreserve": [
    "radial_preserve"
  ],
  "RadialBlocks": [
    "radial_blocks"
  ],
  "RadialExterior": [
    "radial_exterior_estimate"
  ],
  "RadialTheorem": [
    "radial_unit",
    "radial_unit_lp",
    "radial_unit_infty"
  ],
  "RadialPair": [
    "radial_pair_energy"
  ],
  "RadialPairUnit": [
    "radial_pair_unit"
  ],
  "RadialBertrand": [
    "radial_arch_places",
    "radial_bertrand_compare",
    "radial_bertrand"
  ],
  "RadialBertrandMinimum": [
    "bertrand_vector_zero_iff",
    "bertrand_lengths_nonempty",
    "bertrand_length_gt",
    "radial_bertrand_minimum"
  ],
  "RadialFinite": [
    "radial_finite_support",
    "radial_finite_pole",
    "radial_finite_gap"
  ],
  "RadialWeighted": [
    "radial_log_two",
    "radialLp_of_large_place",
    "radialLp_of_unit"
  ],
  "RadialLehmer": [
    "radial_lehmer_lp",
    "radial_lehmer_infty"
  ],
  "RadialLocalDegree": [
    "radial_local_pos",
    "radial_local_le"
  ],
  "FiliMiner": [
    "fili_miner_lp",
    "fili_miner_infty"
  ],
  "PairedFili": [
    "paired_radial_unit_lp",
    "paired_radial_unit_infty",
    "paired_fili_miner_lp",
    "paired_fili_miner_infty"
  ],
  "RadialAllScales": [
    "radial_all_scales"
  ],
  "RadialEnvelope": [
    "radial_envelope_first",
    "radial_envelope_second"
  ],
  "RadialEnvelopeUnit": [
    "radial_unit_envelopes",
    "radial_unit_stability"
  ],
  "RadialJointLimit": [
    "radial_joint_limit",
    "radial_joint_square",
    "radial_joint_square_limit",
    "radial_joint_liminf",
    "radial_unit_joint_limit"
  ],
  "RadialWindowPlace": [
    "window_lp_nonneg",
    "window_arch_power",
    "window_nonunit_power",
    "window_attach",
    "window_easy"
  ],
  "RadialWindowPower": [
    "radial_window_power"
  ],
  "RadialWindowMean": [
    "radial_quadratic_tangent",
    "radial_window_mean",
    "radial_window_split"
  ],
  "RadialWindowUnit": [
    "radial_window_budget",
    "radial_window_unit"
  ],
  "RadialWindow": [
    "radial_window_first",
    "radial_window_second",
    "radial_window_of_bounds",
    "radial_window"
  ],
  "RadialWindowFinite": [
    "radial_window_finite",
    "radial_window_unit_finite"
  ],
  "RadialWindowPhi": [
    "radial_phi_le",
    "radial_phi_nonneg",
    "radial_window_phi"
  ],
  "RadialWindowBound": [
    "radial_window_places"
  ],
  "RadialWindowTransfer": [
    "radial_window_transfer_eventually",
    "radial_window_transfer"
  ],
  "RadialWindowLimits": [
    "radial_window_limits"
  ],
  "FiliMinerWindow": [
    "fili_miner_window"
  ],
  "RadialWindowCritical": [
    "paired_radius_product",
    "phi_full",
    "fili_miner_window_full"
  ],
  "RadialSharpSlit": [
    "sharp_slit_lower"
  ],
  "RadialSharpLower": [
    "radial_sharp_lower_finite",
    "radial_sharp_lower"
  ],
  "RadialSharpProfile": [
    "radial_sharp_profile"
  ],
  "RadialSharpEstimate": [
    "sharp_pair_estimate"
  ],
  "RadialSharpLimit": [
    "radial_sharp_limit",
    "radial_sharp_limit_exists",
    "radial_sharp_dim_card",
    "radial_sharp_dim_tendsto",
    "radial_sharp_vector_sum",
    "radial_sharp_vector_moment",
    "radial_sharp_vector_limit"
  ],
  "RadialSharpDilation": [
    "sharp_den_limit",
    "sharp_den_condition"
  ],
  "RadialSharpAdmissible": [
    "sharp_pair_cost",
    "sharp_both_signs",
    "radial_window_attainment"
  ],
  "RadialLogDescent": [
    "radial_log_slit_eq",
    "radial_log_double",
    "radial_log_descent",
    "radial_unit_log_admissible"
  ]
}
def run():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if set(ORDER)!={f.stem for f in ROOT.glob("*.lean")}:
        raise RuntimeError("Source list differs from inventory")
    src=os.environ.get("LEAN_PATH","")
    deps=[str(Path(s).resolve()) for s in src.split(os.pathsep) if s and Path(s).resolve()!=ROOT]
    version=subprocess.check_output([LEAN,"--version"],text=True,encoding="utf-8").strip()
    print(version,flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT,prefix="build-") as tmp:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+deps),TEMP=tmp,TMP=tmp,TMPDIR=tmp)
        hashes={}
        needs={}
        for mod in ORDER:
            target=Path(tmp,mod+".lean")
            raw=(ROOT/target.name).read_bytes()
            data=raw.decode("utf8")
            if re.search(r"\b(sorry|admit|native_decide|sorryAx|axiom|unsafe)\b", data):
                raise RuntimeError("Review "+target.name)
            target.write_bytes(raw)
            hashes[mod]=hashlib.sha256(raw).hexdigest()
            needs[mod]={m for m in re.findall(r"^import (\w+)", data, re.M) if m!="Mathlib"}
            if not needs[mod].issubset(ORDER):
                raise RuntimeError("Missing dependency for "+mod)
        def compile_module(mod):
            step=subprocess.run([LEAN,"-j2",mod+".lean","-o",mod+".olean"],cwd=tmp,env=env,
                text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            out=step.stdout.strip()
            if step.returncode or any(s in out for s in ["sorryAx","error:","warning:"]):
                raise RuntimeError(mod+"\n"+out)
            report="[propext, Classical.choice, Quot.sound]"
            for line in out.splitlines():
                if "depends on axioms:" in line and not line.endswith(report):
                    raise RuntimeError(line)
            for th in CHECKS.get(mod,[]):
                if "'Frontier."+th+"' depends on axioms: "+report not in out:
                    raise RuntimeError("Missing axiom report for "+th)
            return out
        remaining=list(ORDER)
        finished=set()
        active={}
        nworkers=max(1,int(os.environ.get("PROOF_JOBS","2")))
        with ThreadPoolExecutor(max_workers=nworkers) as pool:
            while remaining or active:
                for mod in remaining.copy():
                    if len(active)>=nworkers:
                        break
                    if needs[mod]<=finished:
                        active[pool.submit(compile_module,mod)]=mod
                        remaining.remove(mod)
                if not active:
                    raise RuntimeError("Circular dependencies")
                done,_=wait(active,return_when=FIRST_COMPLETED)
                for task in done:
                    mod=active.pop(task)
                    out=task.result()
                    print(mod+".lean",hashes[mod],flush=True)
                    if out: print(out,flush=True)
                    finished.add(mod)
        if "--replay" in sys.argv:
            replay=ROOT/"audit"/"Replay.lean"
            print("Replay.lean",hashlib.sha256(replay.read_bytes()).hexdigest(),flush=True)
            subprocess.run([LEAN,"-j2","--run",str(replay),*ORDER],cwd=tmp,env=env,check=True)
        print("PASS",len(finished),"modules. All sources compiled in an empty build directory.",flush=True)
if __name__=="__main__":
    run()
