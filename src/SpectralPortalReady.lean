import SpectralPortalFrame

/-!
# The portal inequality on every sufficiently fine mesh
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Haar (sample Division)
variable (t₀ : Index P.plan.process.grade → ℝ) (S : Finset ℕ)
local notation "q₀" => Row.ratio y j

variable (Z₀ : P.Rigged P.packetLog) (H₀ : ℕ) (w : ℕ)
local notation "Q₀" => (fun v : FinPlace E => DualPair.Q (r.paired v))
local notation "Y₀" => (fun v : FinPlace E => F.refineAt q₀ v w)

variable {ε : ℝ}
local notation "u₀" => (1 + Haar.tol w)

theorem frame_limit (ε : ℝ) :
    Tendsto (fun a => P.portalFrame S ε (1 + Haar.tol a)) atTop
      (𝓝 (P.frameCost ε - shiftError E y j (2*m))) := by
  have h₁ : Tendsto (fun a => 1 + Haar.tol a) atTop (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using Haar.tol_limit.const_add 1
  have h := (h₁.mul_const (r.gridFlag (2*m) S + shiftError E y j (2*m))).const_sub
      (P.frameCost ε + r.gridFlag (2*m) S)
  rw [one_mul,show P.frameCost ε + r.gridFlag (2*m) S -
      (r.gridFlag (2*m) S + shiftError E y j (2*m)) =
    P.frameCost ε - shiftError E y j (2*m) by ring] at h
  exact h

def Secured (L H N : ℕ) (f : ℕ → ℝ) (ε : ℝ) :=
  ∀ {a b : ℝ} (R : V.Split r F S Q₀ Y₀ a b),
    let B := P.tunedBundle R L H N f ε u₀
    B.lhs + weightCount E S * P.deducted t₀ + (Z₀.H+1) * P.inputMass - B.det - B.frame +
      (∑ i ∈ B.packets, (B.order i).product) - (∑ i ∈ B.packets, (B.order i).contact) ≤
        P.totalWindfall t₀ S Z₀ H₀ w

theorem secure (hf : F.Follows (V.trace F) L H N f) (hr : P.room ε)
    (hi : ∀ x i, P.plan.input x i ≤ H₀)
    (hm : ∀ x i, (V.schedule r F).list m m x i ≤ H₀)
    (hc : (∑ v ∈ points E S, v.place.weight * P.correctionAt Z₀ H₀ v) =
      P.archCharge Z₀ H₀) :
    ∀ᶠ w in atTop, P.Secured t₀ S Z₀ H₀ w L H N f ε := by
  have he := (P.total_amount_limit t₀ S hf).add (P.frame_limit S ε)
  have ha := P.archCharge_le Z₀ hi hm
  have lt : r.gridVolume F (V.trace F) (2*m) S L H N f + weightCount E S * P.deducted t₀ +
      (log (operatorBound E s n K m) + 2) * P.inputMass <
      r.gridVolume F (V.trace F) (2*m) S L H N f + weightCount E S * P.deducted t₀ +
      (P.frameCost ε - shiftError E y j (2*m)) := by
    unfold room at hr
    unfold frameCost
    linarith only [hr]
  filter_upwards [he.eventually (lt_mem_nhds lt)] with a hw
  intro b b' R
  dsimp only [tunedBundle,Bundle.lhs,bundle]
  rw [P.windfall_total t₀ S Z₀ H₀ a hc,P.packet_products S a]
  linarith only [hw,ha]

#print axioms secure


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
