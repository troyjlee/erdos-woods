import SpectralFrugal

/-!
# Uniform charges for all input and output lines of a scalar request

Charges may be negative. The counts come from exact sums of the
profiles, including the last residual of each sink.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension
variable [Fintype ι] {P : Extension X Y ι K d Z}
  {c : (X → ℕ) → ℝ} {v : ℝ} (hi : ∀ a, P.Offered a → c a ≤ v)
  (ho : ∀ a, P.Pairable a → c a ≤ v)

namespace Demand
variable (U : P.Demand)

include hi in
theorem packets_le :
    (∑ k ∈ range (2*K), tally (U.trail.packet k) c) ≤ (2*(K:ℝ)) * (Fintype.card ι * v) := by
  calc
    _ ≤ ∑ _k ∈ range (2*K), Fintype.card ι * v :=
      sum_le_sum fun k _ => tally_le _ _ fun i => hi _ (U.offered k i)
    _ = _ := by simp [nsmul_eq_mul]

include ho in
variable (E) in
theorem all_le :
    (sink E U.trail.input U.trail.packet (2*K)).outputs c ≤
      (2*(K:ℝ)+1) * (Fintype.card ι * v) := by
  rw [sink_outputs]
  calc
    _ ≤ (∑ _k ∈ range (2*K), Fintype.card ι * v) + Fintype.card ι * v :=
      add_le_add (sum_le_sum fun k _ => tally_le _ _ fun i => ho _ (U.pairable k i))
        (tally_le _ _ fun i => ho _ (U.last_pairable i))
    _ = _ := by simp [nsmul_eq_mul,add_mul]

end Demand

namespace Request
variable (R : P.Request) (E)

include hi in
theorem produce_packets :
    (R.produce E).inputs c ≤ (4*(K:ℝ)+3) * (Fintype.card ι * v) := by
  rw [produce_inputs]
  have ha := tally_le (full (P:=P)) c fun i => hi _ (offered_full i)
  have hb := tally_le R.high c fun i => hi _ (R.offered_high i)
  have hc := tally_le R.marked c fun i => hi _ (R.offered_marked i)
  exact (add_le_add (add_le_add ha (add_le_add hb (R.first.packets_le hi)))
    (add_le_add hc (R.second.packets_le hi))).trans_eq (by ring)

include ho in
theorem produce_residues :
    (R.produce E).outputs c ≤ (4*(K:ℝ)+2) * (Fintype.card ι * v) := by
  rw [produce_outputs]
  exact (add_le_add (R.first.all_le E ho) (R.second.all_le E ho)).trans_eq (by ring)

include hi in
theorem absorb_packets :
    (R.absorb E).inputs c ≤ (2*(K:ℝ)) * (Fintype.card ι * v) := by
  rw [absorb,sink_inputs]
  exact R.main.packets_le hi

include ho in
theorem absorb_residues :
    (R.absorb E).outputs c ≤ (2*(K:ℝ)+1) * (Fintype.card ι * v) :=
  R.main.all_le E ho

#print axioms produce_packets
#print axioms produce_residues
end Request
end Extension
end ErdosWoods.Comparison.Orders.Filtration
