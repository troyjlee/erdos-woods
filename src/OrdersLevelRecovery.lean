import OrdersLevelInputs

/-! # Recovery of all auxiliary prices before choosing the level -/
set_option maxRecDepth 13000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

namespace Program
open Palette
variable {S : Setup K D s m B ε} (P : Program S M A G l)
  {α : Type} {penalty : α → ℝ}

include P
variable {J : Type} (r : J → ℕ)

theorem eps : 0 ≤ slack G := by have := P.pos;unfold slack; positivity
theorem small_debit :
    (4*unit G + P.debit + unit G)*G ≤ P.I.mass*S.batch G/2 :=
  marker_error ((by norm_num : (10:ℝ) ≤ 12).trans P.strong) P.count P.packet.hb P.dir

theorem base_debit : 4*unit G + P.debit + unit G ≤ P.I.mass*S.batch G/2 := by
  rw [←one_mul (4*_+_+_)]
  exact le_trans (mul_le_mul_of_nonneg_right P.one (by unfold debit unit; positivity))
    ((mul_comm _ _).le.trans P.small_debit)

theorem recover [Finite α] [IsGalois ℚ K]
    (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l)
    (hr : ∀ j, r j ∣ D^(G^98)) :
    ∀ᶠ g : ℝ in atTop, ∀ (Z : P.V.Display G (G^2) G g) (W : System K), ∀ j,
      Instructions.Calibrated S.β P.method (P.sources penalty) P.eps Z W penalty
        (Tuning.time G) (Tuning.high G) (span G) (S.base G) 1 (r j) := by
  have hb : upper m G + Deck.bias m (cap G) (span G) = Tuning.high G :=
    sub_add_cancel _ _
  rw [←hb]
  have := P.pos
  exact P.packet.calibrated_array S.β S.R (Nat.cast_nonneg l) (P.layers (penalty:=penalty))
    P.dir P.good S.pos S.convert S.cost S.height (by unfold tolerance; positivity)
    (by unfold unit; positivity) P.runs (fun i => by rw [hb];exact P.tail _ (size_le i))
    P.eps r (P.tile_width hπ) (fun i j => size_dvd P.two P.linear i (hr j))
    P.fit (fun i => P.ready _ _ (size_le i)) P.time (time_upper P.one)
    (fun i => P.lag _ (size_le i)) (fun i => P.waste _ _ (size_le i))
    P.base_debit P.error

#print axioms recover
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
