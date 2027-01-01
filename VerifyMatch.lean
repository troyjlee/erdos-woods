import Lean

/-!
# Independent checks for the matching estimates

The default mode replays the new proof over the separately checked
FourBound module. With --full it replays the entire dependency closure
from an empty Lean kernel. Both modes check axioms and theorem types.
-/

open Lean

private def targets : List Name :=
  [`match_height, `match_power, `match_power_tight, `match_center_ten, `match_center_eleven,
   `match_endpoint_seventeen, `match_no_center_nine, `match_center_jump, `match_center_jumps,
   `match_power_ten, `match_power_eleven, `match_power_fourteen_tight,
   `SquareRate.full_gcd, `match_center_ten_small, `match_center_eleven_small,
   `match_center_fourteen, `match_center_fifteen, `match_center_fraction,
   `match_center_ratio, `match_center_82_9, `match_ratio_82_9,
   `match_center_19_2, `match_ratio_19_2, `match_center_ten_fine, `match_center_eleven_fine,
   `match_center_fourteen_fine, `match_center_fifteen_fine,
   `match_center_67_7, `match_ratio_67_7,
   `match_center_48_5, `match_ratio_48_5,
   `match_center_29_3, `match_ratio_29_3,
   `match_no_center_29_3, `match_strict_29_3,
   `match_ratio_at_least_ten, `match_center_ten_exact,
   `match_center_ten_defect, `Benelux.tenExcess_iff, `match_high_split,
   `match_high_mass, `match_high_rational, `match_high_upper, `match_high_average,
   `match_high_trade,
   `match_concentration_count, `match_concentration_share,
   `match_concentration_candidates, `match_concentration_far,
   `match_concentration_away, `match_concentration_neighbors, `match_concentration_order,
   `Benelux.Shared.mersenne_factors,
   `Benelux.Shared.prime_power_predecessor,
   `Benelux.Shared.order_descent,
   `Benelux.excess_spacing_min, `Benelux.excess_gap,
   `match_concentration_scaled, `match_concentration_cofactor,
   `match_concentration_powers, `match_concentration_factor,
   `match_concentration_prime_power, `match_concentration_exponents,
   `match_dividing_count, `match_dividing_rates,
   `match_dividing_sample, `log_singlePart_lower,
   `singlePart_lower, `singlePart_skipped,
   `singlePart_prime_quotient, `simple_neutral_prime,
   `simple_neutral_outside, `prime_quotient_power_cofactor,
   `selected_cofactor_one, `square_quotient_split,
   `square_quotient_endpoint_cofactor, `match_concentration_joint,
   `match_concentration_signed, `match_concentration_ends,
   `match_two_primes, `match_two_residue,
   `match_two_near, `match_two_neighbors,
   `Benelux.Concentration.quadratic_bound, `Benelux.Concentration.endpoint_bound,
   `Benelux.Concentration.cofactor_gcd, `Benelux.Concentration.signed_exact,
   `match_multiplier, `match_multiplier_ninth,
   `match_power_order, `match_neutral,
   `match_incomparable, `match_two_unique,
   `match_two_pure, `match_two_separation,
   `match_two_orders, `match_two_periods,
   `match_two_near_sharp, `match_two_neighbors_sharp,
   `match_two_no_neighbors, `square_endpoint_cofactor,
   `square_endpoint_pure, `square_endpoint_pure_cut,
   `square_endpoint_cut, `square_endpoint_below_ten,
   `square_endpoint_below_three,
   `match_remainder, `match_two_base_bound,
   `match_two_large_prime, `match_two_odd_distance,
   `match_excess_ratio, `match_concentration_short,
   `match_excess_near, `match_excess_near_bounded,
   `selected_cofactor_le_two, `selected_cofactor_one_200,
   `match_two_one_200, `match_two_repeated,
   `selected_square_parity, `match_two_structure,
   `match_two_order_200, `match_signed_order,
   `match_orbit_totient, `match_orbit_layer,
   `match_orbit_witness, `match_orbit_support,
   `match_orbit_radical, `match_two_orbits,
   `match_orbit_primitive, `match_orbit_pair,
   `match_orbit_cyclotomic,
   `match_shared_triples, `match_repeated_gap,
   `match_prime_gap, `match_prime_neutral,
   `match_prime_cofactor, `match_two_40, `match_two_unique_40,
   `match_excess_weighted, `match_excess_split,
   `match_excess_dichotomy, `match_excess_small_factor,
   `match_weighted_short, `match_weighted_near,
   `match_weighted_near_bounded, `match_strict_short,
   `match_strict_near, `match_strict_near_bounded,
   `match_weighted_away, `match_strict_away,
   `match_thirteen_excess, `match_thirteen_jump,
   `match_concentrated_thirteen, `match_shared_unique,
   `match_concentrated_unique, `match_simple_step,
   `match_double_step, `match_double_product,
   `match_low_neutral, `match_simple_high,
   `match_simple_product_327, `match_simple_neutral_327,
   `mixed_simple_cofactor, `mixed_simple_neutral,
   `mixed_gap_cofactor, `mixed_odd_step,
   `match_proper_factor, `match_mixed_first,
   `match_factor_residue, `match_mixed_period,
   `match_joint_period, `match_joint_long,
   `match_divisor_spacing, `match_divisor_product,
   `match_short_power, `match_double_period,
   `match_common_divisor, `match_carrier,
   `match_three_fiber,
   `match_center_steps, `endpoint_jumps, `SquareRate.rational_cap]

/-- Collect types and bodies, including opaque proofs and mutual inductive blocks.
Lean's replay skips partial and unsafe declarations, so reject them here. -/
private def closure (proof reference : Environment) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := targets.map (`ErdosWoods.Three ++ ·)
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

private def overFour (all : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let base ← importModules #[{module := `FourBound}] {}
  for t in targets do
    if base.contains (`ErdosWoods.Three ++ t) then
      throw <| IO.userError s!"Match target already in base {t}"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n, c) in all do
    if let some b := base.find? n then
      unless b.toConstantVal == c.toConstantVal && b.value? == c.value? do
        throw <| IO.userError s!"Changed declaration in FourBound {n}"
    else
      fresh := fresh.insert n c
  IO.println s!"Replaying {fresh.size} declarations over FourBound."
  (← IO.getStdout).flush
  base.toKernelEnv.replay fresh

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--full"] do
    throw <| IO.userError "Expected no arguments or --full"
  initSearchPath (← findSysroot)
  let reference ← importModules #[{module := `Match.Reference}] {}
  let proof ← importModules #[{module := `Match.All}] {}
  let all ← closure proof reference
  for t in targets do
    let some (.defnInfo r) := reference.find? (`MatchReference ++ t)
      | throw <| IO.userError s!"Missing reference statement for {t}"
    let absent := r.value.getUsedConstants.filter fun n => !all.contains n
    unless absent.isEmpty do
      throw <| IO.userError s!"Missing dependencies of {t} in the proof closure {absent}"
  let checked ← if args == [] then overFour all else do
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
    let n := `ErdosWoods.Three ++ t
    let some (.thmInfo h) := checked.find? n | throw <| IO.userError s!"Expected theorem {n}"
    let some (.defnInfo r) := reference.find? (`MatchReference ++ t)
      | throw <| IO.userError s!"Missing reference statement for {n}"
    unless h.levelParams.isEmpty && r.levelParams.isEmpty && r.type == mkSort .zero do
      throw <| IO.userError s!"Unexpected parameters or reference type for {n}"
    let test := Declaration.thmDecl {
      name := `MatchChecked ++ t, levelParams := [], type := r.value, value := mkConst n }
    unless (checked.addDeclCore 0 0 test none).isOk do
      throw <| IO.userError s!"Reference type mismatch for {n}"
    IO.println s!"Kernel verified {n} at its independent type."
