import SelectedCascadeGrid
import SelectedCascadeAtlasCost
import SelectedCascadeLiteral
/-! Packing all marked blocks and the literal residual into one solo protocol. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)


abbrev Rows (B : J → Block K A) := Σ j : J, (B j).D
abbrev Index (B : J → Block K A) (E : Type) := Rows B ⊕ E

def mainWin (i : Rows B) := Win.marker (B i.1).I ((B i.1).x i.2) ((B i.1).typed i.2)
def mainBand (i : Rows B) := ((B i.1).band i.2).scale κ hk
def mainTop (i : Rows B) := (B i.1).top i.2

def mount := solo (Q.tap ()) (Sum.elim (mainWin B) Q.win)
  (Sum.elim (mainBand B hk) Q.base) (Sum.elim (mainTop B) (fun i => Q.top i 0))

variable [Fintype E] [Fintype J] [Finite X] [Nonempty X]

omit [Fintype E] [Finite X] [Nonempty X] in
theorem collapse : (∑ j, (B j).test hk) =
    ∑ i, Test.win (mainWin B i) (mainBand B hk i) (mainTop B i) := by
  rw [Fintype.sum_sigma]
  rfl

theorem joined {t : Test K A} (hQ : Q.Match t) :
    (mount B Q hk).Match ((∑ j, (B j).test hk) + t) := by
  rw [collapse]
  constructor
  · intro p hp
    rw [Test.all_add, Test.all_sum] at hp
    rintro (i|i)
    · exact (Test.all_win ..).mp (hp.1 i (mem_univ _))
    exact hQ.win p hp.2 _
  · rw [Fintype.sum_sum_type,map_add,←hQ.fee,map_sum]
    simp only [Test.win,Test.fee_run]
    rfl
  intro v δ L g d
  have he : (mount B Q hk).windows g d =
      (∑ i, Test.win (mainWin B i) (mainBand B hk i)
        (g * (mainTop B i - d * ((mainWin B i).tau / (mainBand B hk i).hi)))) +
      Q.windows g d := by
    rw [windows,Fintype.sum_sum_type]
    rfl
  rw [map_add,map_add,Test.read_add,hQ.read,he,Test.read_add,map_sum,map_sum]
  simp only [Test.win,Test.discount_run,Test.scale_run,Cmd.discount]
  change _ ⊔ (_ ⊔ _) = _ ⊔ (_ ⊔ _)
  exact sup_left_comm ..

#print axioms joined
end Pack
end ErdosWoods.Comparison.Orders.Cascade
