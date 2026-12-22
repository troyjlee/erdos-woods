import SpectralTicket

/-!
# Compositional bounds for raw packets and the two envelope constructions
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}

omit [Fintype X] in
theorem tally_blank (c : (X → ℕ) → ℝ) : tally (blank E X).order c = 0 := tally_void _

namespace Ticket
variable (E) (c) (a : X → ι → ℕ)

theorem fresh (ha : ∀ i, P.Offered (fun x => a x i)) :
    Ticket P c (Recipe.ofProcess (Process.fresh E a)) K 0 where
  inputs f b hb hf := by
    rw [Recipe.inputs_ofProcess]
    exact (tally_le _ _ fun i => hf _ (ha i)).trans (le_mul_of_one_le_left
      (mul_nonneg (Nat.cast_nonneg _) (by assumption)) (by exact_mod_cast P.positive))
  full := by
    rw [Recipe.inputs_ofProcess,mul_comm]
    exact tally_le _ _ fun _ => P.charge_bound _
  outputs f b hb _ := by
    rw [Recipe.outputs_ofProcess,tally_void]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)
  absolute w := by
    exact Controls.mono (Process.fresh_bound _ _) (one_le_pow₀ one_le_two)
  arch := by
    rw [tally_blank,Recipe.inputs_ofProcess,Recipe.outputs_ofProcess,tally_void,zero_add,add_zero,add_zero]
    exact le_rfl

theorem residual (ha : ∀ i, P.Pairable (fun x => a x i)) :
    Ticket P c (Recipe.ofProcess (Process.residual E a)) 1 0 where
  inputs f b hb _ := by
    rw [Recipe.inputs_ofProcess,tally_void]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)
  full := by rw [Recipe.inputs_ofProcess,tally_void]; positivity
  outputs f b _ hf := by
    rw [Recipe.outputs_ofProcess,Nat.cast_one,one_mul]
    exact tally_le _ _ fun i => hf _ (ha i)
  absolute w := by
    rw [pow_one]
    exact Controls.mono (Process.residual_bound _ _) one_le_two
  arch := by
    rw [tally_blank,Recipe.inputs_ofProcess,Recipe.outputs_ofProcess,tally_void,zero_add,add_zero,add_zero]
    exact le_rfl

end Ticket

namespace Extension.Request
variable (E) (R : P.Request) (h : R.Edges c)
include h

theorem supply :
    Ticket P c (R.produce E) (4*K+3) (4*overhead c P) where
  inputs f b _ hf := by
    push_cast
    exact R.produce_packets E hf
  full := R.charge_start E
  outputs f b hb hf := by
    push_cast
    apply (R.produce_residues E hf).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hb)
    exact add_le_add_right (by norm_num : (2:ℝ) ≤ 3) _
  absolute w := by
    have he := R.produce_bound w
    rw [← pow_mul,show (2*K+1)*2=4*K+2 by omega] at he
    exact Controls.mono he (pow_le_pow_right₀ (one_le_two (α:=ℝ)) (by omega))
  arch := by
    rw [tally_blank,zero_add]
    exact R.produce_cost E c h

theorem drain :
    Ticket P c (R.absorb E) (2*K+1) (overhead c P) where
  inputs f b hb hf := by
    push_cast
    apply (R.absorb_packets E hf).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hb)
  outputs f b _ hf := by
    push_cast
    exact R.absorb_residues E hf
  full := by rw [R.charge_stop E]; positivity
  absolute w := Controls.mono (R.absorb_bound w)
    (pow_le_pow_right₀ (one_le_two (α:=ℝ)) (Nat.le_succ _))
  arch := by
    rw [tally_blank,zero_add]
    exact R.absorb_cost E c h

#print axioms supply
#print axioms drain
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
