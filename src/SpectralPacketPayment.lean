import SpectralPacketSupply

/-!
# The simultaneous archimedean allowance for a realized system of packets
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

open Cone WindowPrice Cascade
open ErdosWoods.Comparison.Orders.Tree (Direction Raw Circuit Pitch)
variable {α b₀ J X : Type} [Fintype α] [Fintype b₀] [Fintype J]
  {A₀ : Env X} {η κ ε T : ℝ}
variable (M : Machine E A₀ J P.Packets P.Dimensions)
  {q : Direction η R.shape M.cut.J}
  (z : α → P.Packets → Raw E b₀ A₀ q)
  (hk : 0 < κ) (he : 0 ≤ ε)

variable [Fintype X] [Nonempty b₀] {δ : ℝ}
  (y₀ : α → P.Packets → R.shape.Leaf → ℝ)

def currentFee (δ : ℝ) :=
  ∑ a, ∑ i, Radicals.Active.totalFee (P.allocation R i) (y₀ a i) δ

def Calibrated (e δ : ℝ) :=
  ∀ a i l, Radicals.Active.Fits (P.allocation R i l) l e (y₀ a i l) δ

def Within :=
  ∀ a i l, Radicals.Active.Energy l (z a i) (y₀ a i l)

omit [Fintype J] in
theorem funded (hc : P.Calibrated R y₀ ε δ) (hp : P.Within R M z y₀) :
    Funded hk (P.current R M z hk he T)
      (M.cut.J.mass * Fintype.card b₀ * P.currentFee R y₀ δ) := by
  simp only [current,currentFee,mul_sum]
  exact Funded.sum fun a => Funded.sum fun i =>
    Radicals.Active.solo_funded _ (z a i) hk he (y₀ a i)
      (P.allocation_small R i) (hc a i) (hp a i) T

theorem current_allowance [Nonempty X] {D : WindowPrice.System E}
    (hd : Rule D) {extra : Test E A₀}
    (hold : M.old = P.current R M z hk he T + extra)
    (hc : P.Calibrated R y₀ ε δ) (hp : P.Within R M z y₀) :
    Allowance D κ M.T (M.cut.J.mass * Fintype.card b₀ * P.currentFee R y₀ δ +
      κ * extra.fee) := by
  have h := (((P.funded R M z hk he y₀ hc hp (T:=T)).allowance hd).add extra).add M.common
  rw [M.taps.fee,mul_zero,add_zero,←hold,add_comm] at h
  exact h

#print axioms current_allowance

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
