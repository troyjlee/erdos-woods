import SpectralPacketBatch
import OAI.NumberTheory.Beal.SectorTap.Box

/-! # Finite ranges of unprimed signals -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.PacketBatch
open NumberField Module Finset OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Schedule Sweep Sweep.Bands Implementation
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {η ε : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m]
  {χ Ω R : Type} [Fintype Ω] [Fintype R]
  (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (P : System K) [Profiles]

open ProbeCalculus.SectorTap

omit [NumberField K] [Profiles] in
theorem range_log {d X : Type} [Fintype d] [Finite X] [Nonempty X]
    (β : Basis d ℤ (𝓞 K)) (x : X → 𝓞 K) {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ z i, |(β.equivFun (x z) i : ℝ)| ≤ exp L) :
    log (Set.range x).ncard ≤ Fintype.card d * (L+2) := by
  let r := fun _ : Unit => L
  have hb (a : Set.range x) (i : d) :
      |β.equivFun a.val i| ≤ ⌊exp L⌋ := by
    rcases a with ⟨_,z,rfl⟩
    rw [Int.le_floor,Int.cast_abs]
    exact he _ _
  let f : Set.range x → Box d r :=
    fun a j => ⟨β.equivFun a.val j.2,abs_le.mp (hb a j.2)⟩
  have hfi : Function.Injective f := fun a b hab => by
    apply Subtype.ext
    apply β.equivFun.injective
    ext i
    exact congrArg Subtype.val (congrFun hab ((),i))
  have h := Nat.card_le_card_of_injective f hfi
  rw [←Nat.card_coe_set_eq]
  have : Nonempty (Set.range x) := (Set.range_nonempty x).to_subtype
  refine (log_le_log (by exact_mod_cast Nat.card_pos) (Nat.cast_le.mpr h)).trans ?_
  simpa [Nat.card_eq_fintype_card] using
    log_card_Box_le (S:=d) (r:=r) hl (fun _ => le_rfl)

#print axioms range_log
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
