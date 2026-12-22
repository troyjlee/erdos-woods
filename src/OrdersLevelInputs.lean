import OrdersLevelProgram

/-! # The fixed input alphabet with all its auxiliary copies -/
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
theorem two : 2 ≤ G := by exact_mod_cast ((by norm_num : (2:ℝ) ≤ 12).trans P.strong)
theorem one : (1:ℝ) ≤ G := (by norm_num : (1:ℝ) ≤ 12).trans P.strong
theorem pos : 0 < G := (by decide : 0 < 2).trans_le P.two
theorem linear : l ≤ G := by
  rw [P.eq]
  have hl : 1 ≤ l := by exact_mod_cast ((by norm_num : (1:ℝ) ≤ 12).trans P.large)
  simpa using Nat.pow_le_pow_right hl (by decide : 1 ≤ 8)
theorem layers (i : Fin G → α) : 0 < size l penalty i := size_positive P.two P.linear _

def method := P.packet.compiler S.β S.R (Nat.cast_nonneg l)
def sources (penalty : α → ℝ) := P.packet.array S.β S.R (P.layers (penalty:=penalty)) P.dir

theorem sources_eq {i j : Fin G → α} (h : size l penalty i = size l penalty j) :
    P.sources penalty i = P.sources penalty j :=
  P.packet.array_eq S.β S.R (P.layers (penalty:=penalty)) P.dir h

theorem sources_blank (p : Fin G) {i j : Fin G → α}
    (hi : penalty (i p) = 0) (hj : penalty (j p) = 0) (h : ∀ a, a ≠ p → i a = j a) :
    P.sources penalty i = P.sources penalty j := P.sources_eq (blank_eq p hi hj h)


theorem tile_width (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l) (i : Fin G → α) :
    Family.width (v:=S.v) (m:=m) (D:=D) (size l penalty i) =
      Instructions.width penalty (S.base G) i :=
  layer_width _ P.two P.linear hπ i

theorem begin_cost (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l) :
    Instructions.Startup (c:=G^2) S.β P.method (P.sources penalty) P.V penalty
      (S.base G) (margin l) :=
  P.packet.startup_array S.β S.R _ _ _ P.good S.pos S.convert S.cost S.height
    (P.tile_width hπ) P.length

theorem raw_bound (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l) :
    ∀ a, 0 ≤ penalty a ∧ penalty a ≤ depth G := by
  have h : (G:ℝ) ≤ depth G := by simpa [depth] using power_le P.one (by decide : 1 ≤ 6)
  intro a
  rcases hπ a with h₀|h₀ <;> rw [h₀]
  · exact ⟨le_rfl,(Nat.cast_nonneg _).trans h⟩
  exact ⟨whole_nonneg S.low.gt,P.cut.trans h⟩

def debit := 2 * Fintype.card (P.V.Index G (G^2)) * unit G

theorem small [IsGalois ℚ K] (penalty : α → ℝ) :
    Instructions.SmallSteps (c:=G^2) P.V S.β P.method (P.sources penalty)
      (Tuning.high G) P.debit := by
  have := P.pos
  exact P.packet.small_array S.β S.R _ _ _ P.good S.pos S.convert S.cost S.height
    (by unfold tolerance; positivity) (by unfold unit; positivity) P.runs
    (fun i => P.tail _ (size_le i)) (by unfold Tuning.high; positivity)

#print axioms begin_cost
#print axioms small
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
