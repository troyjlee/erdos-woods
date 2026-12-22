import SelectedArchivePrefix

/-! # The redundant transformed taps preserve prices also at reduced depth -/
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

variable (T : PanelTime K s χ) (ℓ : ℕ)
  (h₀ : base + old = (Q.prior T ℓ).pull hf)
local notation "M₀" => machine hx σ Y d₀ t u ℓ T.prefixDepth hbase hold
include he h₀

theorem prefix_credit (L : ScaledModel v κ) (a : ℝ) :
    ((prefixExtra M₀).scale a).read L ≤ ((base + old).scale a).read L := by
  change ((tuple M₀ ℓ T.prefixDepth).scale a).read L ≤ _
  rw [scale_tuple, D.tuple_read p hx σ Y d₀ t u ℓ T.prefixDepth hbase hold Q hf he,
    h₀,Q.prior_eq]
  rw [map_add,map_add,map_add,map_add,Test.read_add,Test.read_add]
  refine le_sup_of_le_left (le_sup_of_le_right ?_)
  exact le_of_eq (by
    rw [←Test.pull_scale]
    simp only [PacketBatch.prefixBill,Circuit.frontTap,Test.tap,map_sum,Test.scale_run])

theorem retained (L : ScaledModel v κ) :
    (prefixExtra M₀).read L ≤ (base + old).read L := by
  simpa only [Test.scale_one] using
    D.prefix_credit p hx σ Y d₀ t u hbase hold Q hf he T ℓ h₀ L 1


theorem scaled_prior (L : ScaledModel v κ) (a : ℝ) :
    ((priorTest M₀).scale a).read L = (((Q.prior T ℓ).scale a).pull hf).read L := by
  rw [Test.pull_scale,←h₀,priorTest,map_add,Test.read_add]
  exact sup_eq_left.mpr (D.prefix_credit p hx σ Y d₀ t u hbase hold Q hf he T ℓ h₀ L a)

theorem expanded (L : ScaledModel v κ) (e : ℕ) :
    (((Q.prior T (ℓ*e)).pull hf).read L) ≤
      ((priorTest M₀ + tuple M₀ (ℓ*e) T.prefixDepth).read L) := by
  have r := D.scaled_prior p hx σ Y d₀ t u hbase hold Q hf he T ℓ h₀ L 1
  rw [Test.scale_one,Test.scale_one] at r
  rw [Test.read_add,r,D.tuple_read p hx σ Y d₀ t u ℓ T.prefixDepth hbase hold Q hf he,
    Q.prior_eq,Q.prior_eq]
  simp only [map_add,Test.read_add,PacketBatch.prefixBill]
  exact sup_le (sup_le (le_sup_of_le_left <| le_sup_of_le_left le_sup_left) le_sup_right)
    (le_sup_of_le_left le_sup_right)

#print axioms expanded
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
