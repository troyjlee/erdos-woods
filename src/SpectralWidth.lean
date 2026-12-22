import SpectralOperator

/-!
# Total width and mass of the input packets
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
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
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
variable {c : Board E F → Board E F → ℝ}
  (P : V.Presentation r F c n p)

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

def layerCap (C b : ℕ) : ℕ := 2*C*b+3*C

def massCap (E : Type) [Field E] [NumberField E] (s : Size) (n K m C b : ℕ) :=
  copies E s n K m * ((Fintype.card Gal(E/ℚ):ℝ) * (m * (layerCap C b:ℝ)))

theorem packet_bound (i : P.plan.In) (x : Board E F) :
    P.plan.input x i ≤ m * layerCap C (Fintype.card V.B.Label) := by
  let T := r.pointsAt A F
  have hu (g : A.Label → Rows (2*m) → ℕ) (l) (hg : ∀ y k, g y k ≤ 2*Z) :
      (V.extension r F).base x + (V.extension r F).D g x l ≤
        2*m*C * Fintype.card V.B.Label :=
    V.B.expand_le (m:=2*m*C) (q:=fun y => g y l)
      (fun y => (hg y l).trans V.large) (T.side x) (T.pos x)
  rw [show m * layerCap C (Fintype.card V.B.Label) =
      2*m*C * Fintype.card V.B.Label + 3*m*C by unfold layerCap; ring]
  rcases P.cost.all_inputs i with ⟨g,l,U,hg,he⟩|⟨g,l,e,hg,hd,_,he⟩
  · have hz : Z ≤ 3*m*C := by have := V.large; nlinarith only [this,Nat.zero_le (m*C)]
    exact (he x).le.trans (Nat.add_le_add (hu g l hg) (by split <;> omega))
  · exact (he x).le.trans (Nat.add_le_add (hu g l hg) ((hd x).trans V.stepBound))

theorem area_le_one :
    (∑ I : F.Piece, I.val.width) ≤ 1 := by
  rw [Finset.sum_coe_sort,F.cells.widths,Band.width,F.start,div_one]
  exact sub_le_self _ (one_div_pos.mpr F.domain.hi_pos).le

def inputMass := ∑ i, boardMass F (fun g I => P.plan.input (g,I) i)

theorem mass_nonneg (a : Weight F E) : 0 ≤ boardMass F a :=
  sum_nonneg fun _ _ => sum_nonneg fun I _ =>
    mul_nonneg (Nat.cast_nonneg _) I.val.width_pos.le

theorem loss_le : boardLoss F (V.trace F) E (2*m) ≤ P.inputMass := by
  rw [inputMass,P.mass]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg _)

theorem inputMass_le :
    P.inputMass ≤ massCap E s n K m C (Fintype.card V.B.Label) := by
  let w : ℝ := m * (layerCap C (Fintype.card V.B.Label):ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  have h (i : P.plan.In) (g : Gal(E/ℚ)) :
      F.average (fun I => (P.plan.input (g,I) i:ℝ)) ≤ w := by
    have e := mul_le_mul_of_nonneg_left (area_le_one (F:=F)) hw
    rw [mul_one,mul_sum] at e
    refine (sum_le_sum ?_).trans e
    intro I _
    refine mul_le_mul_of_nonneg_right ?_ I.val.width_pos.le
    dsimp only [w]
    exact_mod_cast P.packet_bound i (g,I)
  calc
    _ ≤ ∑ _ : P.plan.In, ∑ _ : Gal(E/ℚ), w :=
      sum_le_sum fun i _ => sum_le_sum fun g _ => h i g
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right P.input_count (mul_nonneg (Nat.cast_nonneg _) hw)

#print axioms inputMass_le
#print axioms loss_le
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
