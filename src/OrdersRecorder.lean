import OrdersStageLength
import OrdersSweepShift

/-! # Pricing a whole tensor family in packet units -/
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

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}

variable {V}
def price (t N u : ℝ) (ℓ : ℕ) :=
  normalized (Fintype.card m * I.mass) (finrank ℚ K * (u*log ℓ))
    (V.press β A₀ x (timeline symbol D.pick h) hh Z G t N u ℓ (D.matrix h))

def deviation (t N u w z : ℝ) (ℓ : ℕ) :=
  discrepancy (D.price h β A₀ x hh Z G t N u ℓ) (D.rate h w ℓ) (D.depth h z)

def limitRate (K : Type) [Field K] [NumberField K] (w B : ℝ) (n : ℕ) :=
  (finrank ℚ K:ℝ) * (w + n * B)
def startupLoss (K : Type) [Field K] [NumberField K] (r : ℝ) :=
  (finrank ℚ K:ℝ) * (r+10)

omit [Nonempty m] in
theorem mixtures [Profiles] (t N u : ℝ) (ℓ : ℕ) :
    Mixtures (D.price h β A₀ x hh Z G t N u ℓ) := by
  apply Mixtures.normalize
  · exact fun _ _ _ hv => V.press_mix β A₀ _ _ hh Z G _ _ _ _ _ hv
  exact mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le

def Calibrated (penalty : α → ℝ) (t N u w E : ℝ) (ℓ : ℕ) : Prop :=
  ∀ i : Fin n → α, ∀ v : Track n c k, v.legal → ∀ y, 0 ≤ y → y ≤ u →
    |V.full β A₀ (x i) v hh Z G t N u y ℓ -
      Fintype.card m * I.mass * (finrank ℚ K * (u*log ℓ) + y*reference K penalty w ℓ i)| ≤
      Fintype.card m * I.mass * E

def Startup (V : Palette q M A δ) (penalty : α → ℝ) (w r : ℝ) : Prop :=
  ∀ i : Fin n → α, ∀ v : Track n c k, v.legal →
    A₀.length (Tree.Source.run (V.path β v) (x i)) + log (ModO.repConstant β + 1) ≤
      width penalty w i + ∑ j, log (factor (V.path β v) j) +
        (r - excess n s k δ)

#print axioms mixtures
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
