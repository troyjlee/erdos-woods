import OrdersStopping

/-! # Averaged outcome for the selected face, in the same units as the sweeps -/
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
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

def cost (t N u z : ℝ) (ℓ : ℕ) :=
  D.price h β A₀ x hh Z G t N u ℓ (D.depth h z)

/-- Difference from the basal run, which already includes the new markers
    and all prefix reductions. -/
def difference (t N u z : ℝ) (ℓ : ℕ) :=
    (D.push p b F).cost (p.val+1) V β A₀ x hh Z G t N u z ℓ -
      (D.push p b (Face.identity hb hH)).cost (p.val+1) V β A₀ x hh Z G t N u z ℓ

def charge (F : Face M A P symbol penalty H B) (n : ℕ) (w : ℝ) (ℓ : ℕ) :=
  𝔼 j, F.depth j * (residual K penalty n w ℓ + F.profit j)

omit [Nonempty m] in
theorem change (t N u w z : ℝ) (ℓ : ℕ) :
    (D.push p b F).deviation (p.val+1) β A₀ x hh Z G t N u w z ℓ -
      (D.push p b (Face.identity hb hH)).deviation (p.val+1) β A₀ x hh Z G t N u w z ℓ =
        D.difference p b F V β A₀ x hh Z G hb hH t N u z ℓ - charge F n w ℓ := by
  have hi := D.increment p b F w z ℓ
  have hzero := D.increment p b (Face.identity hb hH) w z ℓ
  simp only [show (Face.identity (P:=P) hb hH).depth = fun _ => 0 from rfl,
    zero_mul,expect_const univ_nonempty] at hzero
  unfold difference cost deviation discrepancy charge
  linarith only [hi,hzero]

#print axioms change
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
