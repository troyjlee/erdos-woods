import SelectedArchiveTuple
import SpectralBatchSetup

/-! # Internal change of basis at the sampling modulus -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {M : Mesh ι} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m]

open Polar
open Filtration (Column)
variable {R χ : Type} [Fintype R] [DecidableEq R] {κ : ℝ} {v : FinPlace K}
   {L : ScaledModel v κ} {W : World L.series} {cut : Cut}

theorem ctx_inverse : ∃ C, C * D.context p = 1 := by
  choose C hc using D.inverse p.val
  exact ⟨Tensor.box (fun a : {a // a ≠ p} => C a),
    Tensor.inverse (fun a : {a // a ≠ p} => C a) (fun a => D.op p.val a)
      (by intro a; rw [hc])⟩


omit [DecidableEq R] in
theorem ctx_gate (y : W.Val (fun _ => slices p α → 𝓞 K)) :
    (∀ a, W.HasTapMod cut w ℓ (fun i ω => ∑ b, D.context p a b * y i ω b)) ↔
      ∀ j, W.HasTapMod cut w ℓ (fun i ω => y i ω j) := by
  refine ⟨fun h j => ?_,fun h a =>
    World.hasTapMod_pointwise_sum
      (x:=fun b i ω => D.context p a b * y i ω b)
      fun b _ => (h b).mul_left _⟩
  obtain ⟨C,hC⟩ := D.ctx_inverse p
  have h' := World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun a i ω => C j a * ∑ b, D.context p a b * y i ω b)
    (fun a _ => (h a).mul_left _)
  convert h' using 1
  funext i ω
  change y i ω j = (C.mulVec ((D.context p).mulVec (y i ω))) j
  rw [Matrix.mulVec_mulVec,hC,Matrix.one_mulVec]

omit [Fintype m] in
theorem signal_iff {X : Type} (y : m → X → slices p α × R → 𝓞 K)
    (x : W.Val (fun _ => X)) :
    (∀ a k j, W.HasTapMod cut w ℓ (fun i ω => D.signal p y a k j (x i ω))) ↔
      (∀ j k, W.HasTapMod cut w ℓ (fun i ω => y k (x i ω) j)) := by
  have e (k : m) (j : R) := D.ctx_gate (w:=w) (ℓ:=ℓ) (cut:=cut) p
    (W:=W) (fun i ω b => y k (x i ω) (b,j))
  simp only [Prod.forall,D.signal_apply]
  exact ⟨fun h a j k => (e k j).mp (fun b => h b k j) a,
    fun h a k j => (e k j).mpr (fun b => h b j k) a⟩

#print axioms signal_iff
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
