import SelectedArchiveTransform
import SelectedArchiveCover

/-! # Exact preservation of every residue prefix in the new coordinates -/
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

variable {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ} [DecidableEq (γ ⊕ Column N)]
    {X : Type} [Fintype X] [Nonempty X] {A₁ : Env X}
    {xa : slices p α → m → (γ ⊕ Column N) → X → 𝓞 K}
    (hx : ∀ a k i, A₁.Typed I (xa a k i))
    (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)
    (d₀ : slices p α → ℝ) (t : β → ℝ) (u : ℝ) (ℓ₀ : ℕ) (w₁ : ℝ)
    {base old : Test K A₁} (hbase : base.Taps) (hold : old.Pure)
    (Q : PacketBatch K m dir χ (slices p α × (γ ⊕ Column N)))
    {f : X → Q.Space} (hf : A₁.Local Q.env f)
    (he : ∀ a k j x, xa a k j x = D.signal p Q.waves a k j (f x))

include he in
theorem tuple_read (ℓ : ℕ) (w : ℝ) (L : ScaledModel v κ) :
    (tuple (machine hx σ Y d₀ t u ℓ₀ w₁ hbase hold) ℓ w).read L =
      ((Q.prefixBill ℓ w).pull hf).read L := by
  refine Read.ext fun W x h => ?_
  rw [sees_tuple hx σ Y d₀ t u ℓ₀ w₁ hbase hold h]
  simp only [he]
  rw [D.signal_iff p Q.waves (fun i ω => f (x i ω))]
  simp only [PacketBatch.prefixBill,Circuit.frontTap,map_sum,Test.tap,
    Test.pull_run,Cmd.pull,Test.read_sum,World.sees_finset_sup,Finset.mem_univ,
    forall_true_left,h,true_and,Test.read_run,Cmd.read,Tap.sees_read]
  rfl

#print axioms tuple_read
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
