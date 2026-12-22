import SpectralPrimeSupplies
import OrdersAuxiliary

/-!
# Certificates for the tensor on the unmarked auxiliary rows
-/

set_option autoImplicit false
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

def auxWeight (M : Mesh ι) (A : Pattern K s k ι) (symbol : α → Fin (k+1)) (penalty : α → ℝ) (o : slices p α × R) :=
  Tensor.depth (wgt (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) p.val) (insertAt p r o)

structure AuxiliaryBasis (z : ℝ) where
  past : slices p α × R → Finset (slices p α × R)
  idx : slices p α × R → ℕ
  before : ∀ o i, o.2 < i → (o.1,i) ∈ past o
  pivots : Pivots (V.clock.site none).resPrime (D.runMatrix p 1) past
    (D.previousDemand p V r) (D.auxDemand p (V:=V) (Equiv.refl _) r)
  order : ∀ o, ∀ i ∈ past o, idx i < idx o
  compatible : ∀ o, ∀ i ∈ past o, D.initial p z o.1 ≤ D.initial p z i.1
  predicted : Predicted (D.runMatrix p 1) past (auxWeight p r M A symbol penalty)
    (D.auxLogs p (Equiv.refl _) r)

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
