import Three.Blocks.Graph
import Three.Blocks.BinaryParts

/-!
# Subset denominations for the cubic

The weighted table recovers a proportion 886894/1000000 of the repeated
prime powers. Thus log U ≥ 1.77333 log N in the range used here.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Grouped
open Real
export Blocks (cubic cubic_pos primes level lower_level upper_level monomial change_base moment)
namespace Data
export Blocks.Data (target Y S)
end Data

def bucket : Blocks.Catalogue where
  budget := 116
  cap := by decide
  last := 6
  rows := 8
  active := by decide
  weight := coins
  valid := coins_valid
  count := count
  represent := represent
  copies := copies
  loss := 113106
  gain := 886894
  sum_copies := sum_copies
  total := total
  floor := 177342

abbrev Data (N : ℕ) := Blocks.Data N bucket
abbrev primary := bucket.primary
abbrev repeated := bucket.repeated

theorem select {N : ℕ} (hn : 2 ≤ N) (high : 100000 ≤ log N)
    (bad : (primes (cubic N))^2500 ≤ N^2501) : Nonempty (Data N) := by
  apply Blocks.Catalogue.select bucket hn high bad
  intro c n p u hh hc hp he
  norm_num [bucket] at he ⊢
  linarith only [hh,hc,hp,he]

#print axioms select
end ErdosWoods.Three.Grouped
