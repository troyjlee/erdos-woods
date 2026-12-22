import OrdersAuxWitness
import SpectralAuxiliaryBasis

/-! # Past columns and residual size on the context of an auxiliary row -/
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
open Schedule OAI.NumberTheory.Transcendence.Arith Sweep.Bands
variable {q : ℕ} {δ : ℝ} {V : Palette q M A δ}
    (D : Config V symbol penalty H B n c) (p : Fin n)
    {R : Type} [Fintype R] [LinearOrder R] (r : R → α)


def contextPast :=
  Tensor.past (fun l : {l // l ≠ p} => D.pred p.val l)

def contextIndex :=
  Tensor.depth (fun l : {l // l ≠ p} => D.idx l)

theorem context_earlier (i j : slices p α) (h : j ∈ D.contextPast p i) :
    D.contextIndex p j < D.contextIndex p i :=
  Tensor.earlier (fun l : {l // l ≠ p} => D.earlier p.val l) i j h

theorem context_higher (z : ℝ) (i j : slices p α) (h : j ∈ D.contextPast p i) :
    D.initial p z i ≤ D.initial p z j :=
  add_le_add le_rfl (Tensor.higher (fun l : {l // l ≠ p} => D.prior p.val l) i j h)

theorem aux_predict (hr : ∀ i, penalty (r i) = 0) :
    Predicted (D.runMatrix p 1) (Tensor.auxPast (D.contextPast p))
      (auxWeight p r M A symbol penalty) (D.auxLogs p (Equiv.refl _) r) := by
  let f := wgt (n:=n) (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) p.val
  have hwt : auxWeight p r M A symbol penalty =
      fun i => Tensor.depth (fun l : {l // l ≠ p} => f l) i.1 := by
    funext i
    unfold auxWeight insertAt fiber
    rw [Tensor.depth_peel]
    simp [f,wgt,hr]
  have hg : D.auxLogs p (Equiv.refl _) r =
      fun i σ => ∑ l : {l // l ≠ p}, D.logs p.val l (i.1 l) σ := by
    funext i σ
    change Tensor.depth (fun a y => D.logs p.val a y σ)
      (Tensor.peel p (fun _ => α) (r i.2,i.1)) = _
    rw [Tensor.depth_peel]
    simp [Tensor.depth,logs,hr]
  rw [hwt,hg]
  exact Tensor.auxPredicted (Tensor.predicted
    (fun l : {l // l ≠ p} => D.earlier p.val l)
    (fun l : {l // l ≠ p} => D.predicts p.val l))

#print axioms aux_predict
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
