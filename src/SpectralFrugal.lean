import SpectralTwin

/-!
# Counting full-height indicators separately from null packets

Only the starting requests contain full indicators. Each such
indicator counts K times. The 2K subsequent steps use pure packets
whose contribution to this count is zero.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension
variable {P : Extension X Y ι K d Z}

def Plain (P : Extension X Y ι K d Z) (a : X → ℕ) :=
  ∃ (f : Y → ι → ℕ) (i : ι), (∀ y k, f y k ≤ 2*Z) ∧
    ∀ x, a x = P.base x + P.D f x i

def charge (P : Extension X Y ι K d Z) (a : X → ℕ) : ℝ :=
  if P.Plain a then 0 else K

theorem charge_bound (P : Extension X Y ι K d Z) (a : X → ℕ) : P.charge a ≤ K := by
  unfold charge
  split <;> simp

theorem charge_nonneg (P : Extension X Y ι K d Z) (a : X → ℕ) : 0 ≤ P.charge a := by
  unfold charge
  split <;> simp

variable [Fintype ι] (E)

theorem Demand.pure_packets (U : P.Demand) :
    (∑ k ∈ range (2*K), tally (U.trail.packet k) P.charge) = 0 := by
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  exact ite_eq_left (show P.Plain (fun x => U.trail.packet j x i) from
    ⟨U.pathAt (j+1),i,fun y k => (U.path_limits _ y k).2,fun x => rfl⟩)

namespace Request
variable (R : P.Request)

theorem charge_start :
    (R.produce E).inputs P.charge ≤ (↑(4*K+3:ℕ) : ℝ) * Fintype.card ι := by
  rw [produce_inputs,R.first.pure_packets,R.second.pure_packets,add_zero,add_zero]
  refine (add_le_add (add_le_add (tally_le _ _ (fun _ => P.charge_bound _))
    (tally_le _ _ (fun _ => P.charge_bound _))) (tally_le _ _ (fun _ => P.charge_bound _))).trans ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (Fintype.card ι))]

theorem charge_stop : (R.absorb E).inputs P.charge = 0 := by
  rw [absorb,sink_inputs,R.main.pure_packets]

#print axioms charge_start
end Request
end Extension
end ErdosWoods.Comparison.Orders.Filtration
