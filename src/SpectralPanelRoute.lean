import SpectralPoleMatch

/-!
# Route an entire panel from the simultaneous input deliveries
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

variable {u : ℝ} (hu : 0 ≤ u)
open Cone WindowPrice

variable {J X : Type} [Fintype J] [Finite X] [Nonempty X]
  {A₀ : Env X} {κ δ : ℝ}
variable (M : Machine E A₀ J P.Packets P.Dimensions) (hk : 0 < κ)

theorem panel_routed {b' : P.plan.In → ℝ} (Z : P.Rigged b')
    (h : ∀ x : Board E F, M.Served Z.Y hk x.1⁻¹ x.2.val (P.loadAt x))
    (hu' : ∀ i, M.t i + δ ≤ M.U)
    (gap : ∀ j, ∀ i < j, M.t j + δ ≤ M.t i) :
    M.Routed (J:=fun _ => F.Label) r (P.sheets hu) hk δ := by
  obtain ⟨c,_,hc⟩ := P.clear_all Z
  rintro ⟨a,i⟩ w hw hpos
  obtain ⟨x,k,hl,hb,ho,hr⟩ := P.match_poles hu i w hw
  obtain ⟨Q⟩ := hc x
  refine Machine.routed_of_lift (Z:=w) Q.data ?_ (hu' i) (gap i) k ho.le hpos hr
  rw [hl,hb]
  exact h x

#print axioms panel_routed

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
