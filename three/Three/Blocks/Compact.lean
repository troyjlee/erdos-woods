import Three.Blocks.Graph
import Three.Blocks.CompactParts

/-!
# Five factors for the cubic

The weighted table recovers a proportion 10327/11760 of the repeated
prime powers. Thus log U ≥ 1.75593 log N in the range used here.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Compact
open Real
export Blocks (cubic cubic_pos primes level lower_level upper_level monomial change_base moment)
namespace Data
export Blocks.Data (target Y S)
end Data

def five : Blocks.Catalogue where
  last := 4
  rows := 19
  active := by decide
  weight := weight
  valid := valid
  count := count
  represent := represent
  copies := copies
  loss := 1433
  gain := 10327
  sum_copies := sum_copies
  total := total
  floor := 175593

abbrev Data (N : ℕ) := Blocks.Data N five
abbrev primary := five.primary
abbrev repeated := five.repeated

set_option exponentiation.threshold 12000 in
theorem blocks {n : ℕ} (hn : 0 < n) :
    ∃ k : Row, ∃ B : Slot → ℕ, (∀ i, 0 < B i) ∧ primary k B = n ∧
      n^10327 ≤ primes n ^ 10327 * repeated k B ^ 11760 :=
  five.blocks hn

theorem select {N : ℕ} (hn : 2 ≤ N) (high : 100000 ≤ log N)
    (bad : (primes (cubic N))^2500 ≤ N^2501) : Nonempty (Data N) := by
  apply Blocks.Catalogue.select five hn high bad
  intro c n p u hh hc hp he
  norm_num [five] at he ⊢
  linarith only [hh,hc,hp,he]

#print axioms select
end ErdosWoods.Three.Compact
