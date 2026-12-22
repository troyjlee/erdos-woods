import SpectralPortalPrice
import SpectralAccuracy
import SpectralJointSynthesis

/-!
# Paying for the shifted flag inside the existing frame allowance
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

variable {ε u : ℝ} (Z₀ : P.Rigged P.packetLog) (H₀ : ℕ)

def room (ε : ℝ) : Prop :=
  2 * P.inputMass + shiftError E y j (2*m) < J (2*m) * ε

theorem room_eventually (r : Radicals (Row.ratio y j).value E)
    (A : Layout s) (t : A.Piece → ℕ) (catalog : Null.Book A.Label) (K C : ℕ)
    (F : Layout s) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (p d Z : ℕ) (V : Settings A t m K d Z C)
      (P : V.Presentation r F (frequencyCost F) n p), V.B = catalog → P.room ε := by
  have h : 0 < ε/4 := by positivity
  filter_upwards [allowance_small E s n K C (Fintype.card catalog.Label) h,
    shift_small E y j h,eventually_gt_atTop 0] with m ha hs hm
  intro p d Z V P hV
  rw [← hV] at ha
  have h₁ : 0 ≤ P.inputMass := sum_nonneg fun _ _ => mass_nonneg _
  have h₂ := mul_nonneg h₁ (log_nonneg (operator_one E s n K m))
  have h₃ := mul_le_mul_of_nonneg_right P.inputMass_le
    (add_nonneg (log_nonneg (operator_one E s n K m)) zero_le_one)
  have h₄ := mul_pos (Symmetric.J_pos (show 0 < 2*m by omega)) he
  unfold allowance at ha
  unfold room
  linarith only [ha,hs,h₂,h₃,h₄]

def portalFrame (S : Finset ℕ) (ε u : ℝ) :=
  P.frameCost ε + r.gridFlag (2*m) S - u * (r.gridFlag (2*m) S + shiftError E y j (2*m))

def tunedBundle (L H N : ℕ) (f : ℕ → ℝ) (ε u : ℝ) : Bundle P.plan.In P.plan.Out :=
  { P.bundle R L H N f (P.portalFrame S ε u) with
    flag := u * (r.gridFlag (2*m) S + shiftError E y j (2*m)) }

theorem priced_of_tuned (u : ℝ)
    (h : (P.tunedBundle R L H N f ε u).lhs ≤ (P.tunedBundle R L H N f ε u).rhs) :
    P.Priced R L H N f ε := by
  unfold Priced
  refine h.trans (le_of_eq ?_)
  dsimp only [tunedBundle,Bundle.rhs,bundle,portalFrame]
  ring

#print axioms room_eventually
#print axioms priced_of_tuned


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
