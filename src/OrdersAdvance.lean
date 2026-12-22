import OrdersAdjusted

/-! # The objective and increment of a single extension -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

theorem next_train (row : Fin n → α) :
    (D.push p b F).train (p.val+1) row = D.train p.val row ++ [(p,b,symbol (row p))] :=
  timeline_next p b

theorem next_step : (D.push p b F).step (p.val+1) p = F.depth := by
  simp [step,push]

theorem next_gain : (D.push p b F).gain (p.val+1) p = F.profit := by
  simp [gain,push]

theorem other (l : Fin n) (hl : l ≠ p) :
    D.op p.val l = (D.push p b F).op (p.val+1) l ∧
    D.step p.val l = (D.push p b F).step (p.val+1) l ∧
    D.gain p.val l = (D.push p b F).gain (p.val+1) l := by
  have h : l.val < p.val+1 ↔ l.val < p.val := by omega
  simp [op,step,gain,h,push,hl]

variable (hB : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)
include hB hH

theorem next_identity :
    let C := D.push p b (Face.identity hB hH)
    C.op (p.val+1) = D.op p.val ∧
    C.step (p.val+1) = D.step p.val ∧ C.gain (p.val+1) = D.gain p.val := by
  dsimp only
  rw [funext_iff,funext_iff,funext_iff]
  have hc : ∀ l, D.op p.val l = (D.push p b (Face.identity hB hH)).op (p.val+1) l ∧
    D.step p.val l = (D.push p b (Face.identity hB hH)).step (p.val+1) l ∧
    D.gain p.val l = (D.push p b (Face.identity hB hH)).gain (p.val+1) l := by
    intro l
    by_cases hl : l = p
    · subst l
      rw [next_gain,next_step,Face.identity_profit]
      simp [op,push,step,gain,Face.identity]
    exact D.other p b _ l hl
  exact ⟨fun l => (hc l).1.symm,fun l => (hc l).2.1.symm,fun l => (hc l).2.2.symm⟩

omit hB hH
variable [Nonempty α]

omit [Nonempty α] in
theorem average (l) :
    𝔼 j, D.gain h l j = -(finrank ℚ K * 𝔼 j, penalty j) := by
  rw [Fintype.expect_eq_sum_div_card,D.balance,←Finset.mul_sum,Fintype.expect_eq_sum_div_card]
  ring

def residual (K : Type) [Field K] [NumberField K] (penalty : α → ℝ)
    (n : ℕ) (w : ℝ) (ℓ : ℕ) :=
  finrank ℚ K * (w-log ℓ) - (n-1:ℝ) * (finrank ℚ K * 𝔼 i, penalty i)

theorem increment (w z : ℝ) (ℓ : ℕ) :
    density ((D.push p b F).rate (p.val+1) w ℓ)
      ((D.push p b F).depth (p.val+1) z) -
      density (D.rate p.val w ℓ) (D.depth p.val z) =
      𝔼 j, F.depth j * (residual K penalty n w ℓ + F.profit j) := by
  unfold depth rate
  rw [Tensor.shifted p (D.average _) ((D.push p b F).average _)
    (fun l h => (D.other p b F l h).2.2) (fun l h => (D.other p b F l h).2.1)
    (fun j => by simp [step]),next_step,next_gain,Fintype.card_fin]
  exact expect_congr rfl fun j _ => by unfold residual;ring

#print axioms increment
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
