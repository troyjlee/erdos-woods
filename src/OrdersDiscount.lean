import OrdersCold
import OrdersCombinations

/-!
# Discount and finite flag comparison on the auxiliary forms
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
namespace Family
variable (Y : Family K A I) (R : AuxRows K I p) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
variable (hk : 0 < κ)

variable [Profiles] (P : System K) (T : Test K A)

theorem cold (ht : T.Pure) :
    P.C.cost ((T + Y.star R hd hk).discount κ) ≤ P.C.cost (T + Y.direct d) := by
  rw [map_add,ht.discount,Y.discount]
  refine P.C_transfer.cost_le fun Z => ?_
  rw [Test.read_add,Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  refine (Y.reading R hd hk hx.assigns (Y.depth-d)).mpr fun j σ i k => ?_
  exact Form.tap σ ((Y.known hx.assigns d).mp hx j) (.inl rfl)

theorem shifted (F : ∀ j, Flag K (I j))
    (h : ∀ j σ i k, Admissible v σ (F j) (R.part j σ i) (R.row j σ i k)) :
    (P.W v κ).cost (T + Y.star R hd hk) ≤ (P.W v κ).cost (T + Y.localTest F) := by
  refine (P.W_transfer v hk).cost_le fun Z => ?_
  rw [Test.read_add,Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  refine (Y.reading R hd hk hx.assigns Y.depth).mpr fun j σ i k => ?_
  exact Form.flag σ hk ((Y.native hx.assigns F).mp hx j) (h j σ i k)

end Family
#print axioms Family.cold
#print axioms Family.shifted
end ErdosWoods.Comparison.Orders.Discount
