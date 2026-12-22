import SpectralFixed
import SpectralBundle
import OrdersSheetStability

/-!
# Scalar pole sheets with the exact normalized packet mass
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

def scalarSheet (i : P.plan.Out) : Sheet E F.Label where
  col := Prod.fst
  band a := a.2.val
  apart := F.apart
  main _ := 0
  offset a := P.handOrders i a.1 a.2
  mark _ _ := 1
  ne _ _ := by simp
  basis _ := 1
  det _ := by simp
  shift _ := 0
  pos _ := le_rfl
  hand := true

theorem scalar_plain (i : P.plan.Out) (T : Finset (FinPlace E)) :
    (P.scalarSheet i).Plain T := fun _ _ => ⟨rfl,rfl⟩

theorem scalar_mass (i : P.plan.Out) :
    boardMass F (Function.curry (P.residual i)) =
      Fintype.card Gal(E/ℚ) * (P.scalarSheet i).gain 0 := by
  let g := fun b => F.average fun I => (P.handOrders i b I : ℝ)
  have h (σ : Gal(E/ℚ)) :
      F.average (fun I => (P.residual i (σ,I) : ℝ)) = g (r.shade σ) := by
    simp only [g, P.from_hand, residual]
  unfold boardMass
  simp only [Function.curry, h, r.shade_mean g]
  simp only [Sheet.gain, Sheet.mass, scalarSheet, Layout.Label, Fintype.sum_prod_type,
    Fintype.sum_bool,g,Layout.average]
  push_cast
  ring

#print axioms scalar_mass

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
