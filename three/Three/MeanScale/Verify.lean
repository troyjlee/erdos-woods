import Lean

/-!
From the source root run `lean -j2 -s65536 --run Three/MeanScale/Verify.lean`
with Main and Reference built on LEAN_PATH.
Use `certificate` to check the numerical lower limit separately.
Use `catalogue` to check the least slope for the three multiplicities.
Use `benelux` to check the two-term reduction, finite search and divisibility restrictions.
Use `benelux-43` for the larger reverse exponent 43 calculation.
Use `benelux-44` for the height, valuation and reciprocity restrictions.
Use `benelux-pairs` for the unrestricted results on two overlapping pairs.
Use `benelux-large` with the separate original Project 11 build.
After compiling Interval.lean, `interval` checks the joint statements on top of
the two imported bounds and `interval-full` replays everything from scratch.
The two imports are separate. Neither environment is the kernel replay base.
-/

open Lean

private def upperTargets : List Name :=
  [`radical, `inclusion, `counterexample, `centres, `natural, `finite]

private def intervalTargets : List Name :=
  [`ordered_interval, `ordered_interval_iff, `fourth_reverse, `no_fourth_cube,
   `no_reverse_ten, `no_outer_fourths, `dividing_interval, `size_interval, `refined_size_interval, `score_interval,
   `filtered_score_interval]

/-- Collect types and bodies, including opaque proofs and mutual inductive blocks.
Lean's replay skips partial and unsafe declarations, so reject them here. -/
private def closure (proof reference : Environment) (ns : Name) (targets : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := targets.map (ns ++ ·)
  let mut all : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n :: rest := pending | throw <| IO.userError "Empty stack"
    pending := rest
    if all.contains n then continue
    let some c := proof.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if c.name != n || c.isPartial || c.isUnsafe then
      throw <| IO.userError s!"Invalid, unsafe or partial dependency {n}"
    -- A source-level partial definition has an opaque logical placeholder.
    if let .opaqueInfo _ := c then
      if (proof.find? (Compiler.mkUnsafeRecName n)).any (·.isPartial) then
        throw <| IO.userError s!"Partial implementation of {n}"
    if let .axiomInfo a := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      let some (.axiomInfo orig) := reference.find? n
        | throw <| IO.userError s!"Missing standard axiom {n}"
      unless a == orig do throw <| IO.userError s!"Altered standard axiom {n}"
      IO.println s!"Checked standard axiom {n}"
    -- Shared primitives such as Nat.primeFactors must retain their definitions.
    if let some base := reference.find? n then
      unless base.toConstantVal == c.toConstantVal && base.value? == c.value? do
        throw <| IO.userError s!"Changed reference declaration {n}"
    all := all.insert n c
    if let .inductInfo v := c then pending := v.all ++ pending
    for dep in c.getUsedConstantsAsSet do
      unless all.contains dep do pending := dep :: pending
  return all

/-- Replay only the interval argument after independently verifying the two bounds.
The base imports neither the interval proof nor the reference statements. -/
private def combine (all : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let base ← importModules #[{module := `Three.MeanScale.Main}, {module := `Large}] {}
  for t in intervalTargets do
    let n := `ErdosWoods.Three ++ t
    if base.contains n then throw <| IO.userError s!"Interval target already in base {n}"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n, c) in all do
    if let some b := base.find? n then
      unless b.toConstantVal == c.toConstantVal && b.value? == c.value? do
        throw <| IO.userError s!"Changed declaration in interval imports {n}"
    else
      fresh := fresh.insert n c
  IO.println s!"Replaying {fresh.size} declarations over the two imported bounds."
  base.toKernelEnv.replay fresh

private def verify (proofModule ns : Name) (targets : List Name) (useBounds := false)
    (refModule := `Three.MeanScale.Reference) : IO Unit := do
  initSearchPath (← findSysroot)
  let reference ← importModules #[{module := refModule}] {}
  let proof ← importModules #[{module := proofModule}] {}
  let all ← closure proof reference ns targets
  for t in targets do
    let some (.defnInfo r) := reference.find? (`MeanScaleReference ++ t)
      | throw <| IO.userError s!"Missing reference statement for {t}"
    let absent := r.value.getUsedConstants.filter fun n => !all.contains n
    unless absent.isEmpty do
      throw <| IO.userError s!"Missing dependencies of {t} in the proof closure {absent}"
  let checked ← if useBounds then combine all else do
    IO.println s!"Replaying {all.size} declarations from an empty kernel."
    (← IO.getStdout).flush
    (← mkEmptyEnvironment).toKernelEnv.replay all
  for (n, c) in all do
    let some v := checked.find? n | throw <| IO.userError s!"Failed to replay {n}"
    unless v.toConstantVal == c.toConstantVal do
      throw <| IO.userError s!"Replayed type mismatch for {n}"
  -- Ask the kernel to accept each theorem *at the independent type* without
  -- adding any definitions from Reference. This unfolds the project's aliases.
  for t in targets do
    let n := ns ++ t
    let some (.thmInfo h) := checked.find? n | throw <| IO.userError s!"Expected theorem {n}"
    let some (.defnInfo r) := reference.find? (`MeanScaleReference ++ t)
      | throw <| IO.userError s!"Missing reference statement for {n}"
    unless h.levelParams.isEmpty && r.levelParams.isEmpty && r.type == mkSort .zero do
      throw <| IO.userError s!"Unexpected parameters or reference type for {n}"
    let test := Declaration.thmDecl {
      name := `MeanScaleChecked ++ t, levelParams := [], type := r.value, value := mkConst n }
    match checked.addDeclCore 0 0 test none with
    | .error err =>
      throw <| IO.userError s!"Reference type rejected for {n} with {← (err.toMessageData {}).toString}"
    | .ok _ => pure ()
    IO.println s!"Kernel verified {n} at its independent type."

def main (args : List String) : IO Unit := do
  match args with
  | [] => verify `Three.MeanScale.Main `ErdosWoods.Three.MeanScale upperTargets
  | ["benelux-large"] =>
    verify `Benelux.Range `ErdosWoods.Three.Benelux
      [`abc_bound_strong, `witness, `reduced_gap_lt, `exception_bound, `above_cutoff, `finite_exceptions, `remaining,
       `abc_power, `upper_cutoff, `upper_size_iff,
       `witness_scaled, `scaled_gap, `allowance_large, `allowance_interval]
      (refModule := `Benelux.Reference)
  | ["benelux-43"] =>
    verify `Three.BeneluxScanExclusion `ErdosWoods.Three.Benelux
      [`Search43.reverse_43, `Search43.large_drop]
  | ["benelux-44"] =>
    verify `Three.BeneluxCases `ErdosWoods.Three.Benelux
      [`Aligned.endpoint, `Aligned.ceiling_44, `Aligned.neutral_bound,
       `Aligned.odd_change, `Aligned.neutral_three, `Aligned.neutral_location,
       `Cross.odd_parts, `Cross.cube_row,
       `Cross.cube_quotient, `Cross.middle_row_512, `Cross.middle_row]
  | ["benelux-pairs"] =>
    verify `Three.BeneluxBilateral `ErdosWoods.Three.Benelux
      [`Shared.split, `Shared.common, `Shared.project,
       `Shared.obstruction, `Shared.sufficient, `Shared.determinant_identity,
       `Shared.outside_dvd, `Shared.stable, `Shared.multiplier,
       `Overlap.pred_square, `Overlap.pair, `Overlap.positions,
       `Shared.six_nonsquare, `Overlap.residue, `Overlap.eleven,
       `Shared.witness, `Reduced.shifts, `Reduced.square_or_separated,
       `Reduced.support_iff, `Reduced.powers, `Reduced.cost,
       `Reduced.costs, `Reduced.tall, `Reduced.fresh_bound,
       `Reduced.pressure, `Reduced.left_fresh, `Reduced.right_fresh,
       `Shared.both_identity, `Shared.total_coprime, `Shared.both_bound,
       `Shared.shared_bound, `Overlap.split_two, `Overlap.two_constraint,
       `Reduced.upper_test, `Reduced.lower_test,
       `Overlap.two_changes, `Overlap.single, `Overlap.five_gap,
       `Overlap.five_alternative, `Overlap.common_split, `Overlap.common_changes,
       `Overlap.single_common, `Reduced.upper_minors, `Reduced.lower_minors,
       `Reduced.volume_eq, `Shared.centre_ne, `Shared.centre_minor,
       `Shared.even_centre, `Reduced.upper_double, `Reduced.lower_double,
       `Reduced.upper_square, `Reduced.lower_square,
       `Reduced.lower_negative, `Reduced.lower_size, `Reduced.upper_zero_eq,
       `Reduced.upper_size, `Shared.oddGcd_ne, `Shared.exterior_squares,
       `Shared.all_sizes, `Shared.sizes_sufficient,
       `Reduced.first_forms,
       `Reduced.first_exact, `Shared.exact_middle, `Shared.first_product,
       `Shared.first_bound, `Shared.first_obstruction, `Shared.first_sufficient,
       `Reduced.classical_value, `Reduced.dependent_size, `Reduced.size_power,
       `Reduced.size_weighted,
       `Shared.middle_height, `Shared.middle_square, `Reduced.Orders.lower_strict,
       `Reduced.Orders.upper_strict, `Reduced.Orders.lower_search, `Reduced.Orders.upper_search,
       `Reduced.Orders.upper_n, `Reduced.Orders.upper_spacing, `Descent.upper_lattice,
       `Descent.lower_lattice, `Descent.odd_failure, `Descent.prime_power_test,
       `Reduced.Orders.upper_exception, `Reduced.Orders.lower_size_iff,
       `Shared.allowance_bound, `Shared.allowance_obstruction, `Shared.allowance_sufficient,
       `Shared.first_implies_allowance,
       `Shared.allowance_failure,
       `Shared.residual_dvd, `Shared.residual_cases, `Shared.refined_bound,
       `Shared.refined_obstruction, `Shared.refine_test,
       `Shared.commonGap_exact, `Shared.stable_two_iff, `Shared.commonGap_double_stable,
       `Shared.residual_height_except, `Shared.allowance_gt_residual_iff, `Shared.refined_gt_residual_iff,
       `Shared.score_obstruction, `Shared.score_sufficient, `Shared.score_of_refined,
       `Descent.odd_gap_ne, `Descent.odd_plural, `Descent.upper_jump,
       `Descent.lower_jump,
       `Descent.upper_comparison, `Descent.lower_comparison, `Shared.score_up_iff,
       `Shared.score_up_match_iff, `Shared.score_down_iff, `Shared.score_down_even_iff,
       `Shared.endpoint_support, `Shared.square_score_gap, `Shared.dividing_gap,
       `Shared.gap_candidate, `Shared.score_failure,
       `Shared.endpoint_no_squares, `Shared.endpoint_residue_prime, `Shared.multiplier_classes,
       `Shared.dividing_gap_101,
       `Dividing.center_seven, `Dividing.endpoint_five, `Shared.multiplier_three,
       `Shared.common_power_small, `Shared.quotient_independent, `Shared.centre_residue,
       `Shared.centre_square,
       `Dividing.endpoint_six, `Shared.quotient_four_independent, `Shared.centre_rigid,
       `Shared.centre_not_power, `Shared.dividing_gap_531,
       `Shared.even_dependence, `Shared.even_independent, `Shared.dividing_gap_1129,
       `Shared.dividing_jumps, `Shared.dividing_candidate,
       `Shared.dividing_gap_1154, `Shared.cubic_gap, `Shared.even_orders,
       `Shared.five_independent, `Shared.dividing_gap_1155, `Shared.lift_conditions,
       `Cube.separation, `Cube.second_spacing, `Cube.no_pair,
       `Powers.spacing, `Powers.no_two_cubes, `Powers.common_gap,
       `Powers.coprime_exponents, `Shared.pell_small, `Shared.dyadic_exclusion,
       `Shared.balanced_exclusion, `Shared.five_restrictions, `Shared.power_residue,
       `Shared.dividing_start, `Shared.dividing_powers, `Shared.dividing_exponents,
       `Shared.odd_power_neighbor, `Shared.square_center_primes, `Shared.two_prime_center,
       `Shared.sparse_start,
       `Dividing.Nine.no_parameter_power,
       `Dividing.Nine.Fifth.no_parameter_power,
       `Dividing.Nine.common_parameter,
       `Dividing.Nine.odd_separated,
       `Shared.center_straddle,
       `Shared.no_center_half,
       `Shared.no_center_77,
       `Shared.center_low,
       `Shared.center_jump_77,
       `Shared.cubefree_extremes,
       `Regular.sixty,
       `Regular.sixty_six,
       `Shared.even_center_cases,
       `Shared.even_center_ninth,
       `Shared.even_center_index,
       `Dividing.Nine.Fifth.no_nineteenth,
       `Dividing.Nine.odd_nineteen,
       `Shared.center_straddle_43,
       `Shared.no_center_43,
       `Shared.center_low_7,
       `Shared.center_jump_43,
       `Regular.odd_jumps,
       `Regular.odd_forty,
       `Shared.even_center_799,
       `Shared.even_center_orbit,
       `Shared.odd_center_938,
       `Dividing.Nine.Turn.deep_height,
       `Dividing.Nine.Turn.endpoint_size,
       `Dividing.Nine.Sixth.no_parameter_power,
       `Dividing.Nine.Sixth.odd_twenty_one,
       `Shared.center_straddle_95,
       `Shared.no_center_95,
       `Shared.center_low_15,
       `Shared.center_jump_95,
       `Shared.ninth_twelve,
       `Shared.no_mixed_22,
       `Shared.dividing_jump_22,
       `Dividing.window13,
       `Shared.even_multiplier_window,
       `Shared.even_multiplier_jumps,
       `Dividing.Nine.Sixth.no_twenty_third,
       `Dividing.Nine.Sixth.odd_twenty_three,
       `Shared.center_straddle_26,
       `Shared.no_center_26,
       `Shared.center_low_4,
       `Shared.center_jump_26,
       `Shared.fourth_free_extremes,
       `Shared.no_endpoint_eighths,
       `Shared.no_endpoint_ninths,
       `Shared.no_endpoint_tenths,
       `Shared.endpoint_jump_ten,
       `Dividing.window15_tight,
       `Dividing.Nine.Seventh.both_twenty_five,
       `Shared.even_center_ten,
       `Shared.no_center_113,
       `Shared.center_separated_113,
       `Shared.center_straddle_61,
       `Shared.center_separated_61,
       `Shared.no_center_61,
       `Shared.center_low_9,
       `Shared.center_jump_61,
       `Shared.center_spread_52,
       `Shared.center_fourth_obstruction,
       `Shared.endpoint_seven,
       `Shared.dividing_jumps_seven,
       `Shared.center_ne_1023,
       `Shared.no_endpoint_elevenths,
       `Shared.endpoint_jump_eleven,
       `Dividing.window16,
       `Shared.center_mass,
       `Shared.center_denominators,
       `Shared.center_common,
       `Shared.center_jump_35,
       `Shared.no_center_35,
       `Shared.center_separated_35,
       `Shared.center_low_5,
       `Shared.center_jump_79,
       `Shared.no_center_79,
       `Shared.center_separated_79,
       `Shared.center_low_11,
       `Dividing.Nine.separate_divisor,
       `Dividing.Nine.odd_lower,
       `Dividing.Nine.fourth_height,
       `Dividing.Nine.odd_gcds,
       `Dividing.Nine.odd_endpoints,
       `Regular.fifteenth,
       `Shared.ninth_twenty,
       `Shared.ninth_both,
       `Shared.no_mixed_powers,
       `Shared.dividing_jump_mixed,
       `Dividing.sharp_window,
       `Dividing.Tenth.center_window,
       `Dividing.Tenth.defect,
       `Dividing.Tenth.middle_filter,
       `Dividing.Tenth.dominant_power,
       `Dividing.Tenth.center_size,
       `Shared.no_twenty_five,
       `Dividing.Nine.odd_separation,
       `Dividing.Nine.odd_impossible,
       `Shared.odd_endpoint_product,
       `Shared.no_three_ninths,
       `Shared.dividing_jump_nine,
       `Regular.of_small_divisor,
       `Regular.jumps,
       `Regular.support,
       `Shared.even_split,
       `Shared.ninth_endpoints,
       `Dividing.center_eight_of_gap, `Dividing.center_eight, `Dividing.center_nine_of_square,
       `Dividing.missing_both, `Dividing.Nine.height, `Dividing.center_window,
       `Shared.center_extremes, `Shared.center_profile, `Shared.dividing_jumps_eight, `Shared.aligned_four,
       `Shared.dividing_four, `Shared.dividing_six_primes, `Shared.unused_either,
       `Shared.centre_of_square, `Shared.odd_base, `Shared.four_sign,
       `Shared.Val.valuation_bound, `Shared.multiplier_bounds]
  | ["benelux"] =>
    verify `Three.BeneluxCases `ErdosWoods.Three.Benelux
      [`gap_dvd, `determinant, `obstruction, `sufficient,
       `dependent_iff, `dependent_bound, `search_bound, `initial_bound,
       `multiplier_gap, `power_gap, `Mixed.classification, `Cubic.power_seven,
       `Divisible.fourth_cap, `SquareCube.first, `SquareCube.second,
       `CubicCaps.size, `Divisible.crossed_fourth_interval, `CubicCaps.thirty_two,
       `CubicCaps.sharp, `SquareStep.first, `SquareStep.second, `CubicCaps.short_gap,
       `CubicCaps.square_gap, `CubicCaps.height, `Mixed.fourth,
       `CubicCaps.fourth_gap, `CubicCaps.finer_height,
       `SquareStep.first_eleven, `SquareStep.second_eleven,
       `triple_square, `triple_cube, `Mixed.triple,
       `weighted_sum, `reciprocal_sum, `three_primes,
       `joint_power, `joint_height, `Fourths.height,
       `Fourths.reverse_cubes, `Fourths.reverse_ratios, `Fourths.reverse_exponents,
       `Fourths.decreasing, `Reverse.cubes, `Reverse.squares,
       `Joint.powers, `Joint.sum, `Joint.exponents,
       `Tight.square_cube_sharp, `Tight.square_fourth, `Tight.height,
       `Tight.losses_four, `Tight.individual, `Tight.individual_four,
       `Tight.reverse_28, `Tight.gap_41, `Tight.reverse_9,
       `Tight.reverse_10, `Tight.gap_13, `Reverse.fourth,
       `Reverse.witness, `Reverse.central,
       `Tight.adjacent, `Tight.no_overlap, `Tight.gap_ceiling,
       `Tight.adjacent_ceiling, `Tight.comparison, `Tight.smaller_ceiling,
       `Tight.adjacent_smaller, `Tight.smooth, `Reverse.no_cubes,
       `Reverse.three_gains,
       `Reverse.outer_fourths, `Tight.far, `Tight.uniform_ceiling,
       `Tight.uniform_smaller, `Tight.short_quotients, `Tight.smooth_512,
       `Tight.boxes,
       `Tight.reverse_41, `Tight.large_drop,
       `triple_mod_eight, `crossed_square_cube, `crossed_multiplier,
       `Tight.far_odd, `Tight.gap_44, `Tight.dyadic,
       `Tight.residues_44, `Tight.ordinary_drop,
       `Next.ceiling_42, `Next.ceiling_43, `Next.ceiling_44,
       `Next.boxes, `Next.reverse_42, `Next.large_drop, `restrictions]
  | ["catalogue"] => verify `Three.Blocks.Catalogue `ErdosWoods.Three.Grouped.Catalogue [`optimal]
  | ["certificate"] => verify `Three.Decoupled.Certificate `ErdosWoods.Three.Decoupled [`certificate_floor]
  | ["interval"] => verify `Interval `ErdosWoods.Three intervalTargets true
  | ["interval-full"] => verify `Interval `ErdosWoods.Three intervalTargets
  | _ => throw <| IO.userError "Expected no arguments, benelux-large, benelux, benelux-43, benelux-44, benelux-pairs, catalogue, certificate, interval or interval-full"
