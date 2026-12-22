import OrdersHearings
import OrdersSeparateTile

/-!
# Uniform cost of recovering the undiscounted signal

The conjugate-dependent residue estimate applies at a large
unramified place. A finite sum argument makes a single lower threshold
work for all coordinates, irrespective of the auxiliary basis.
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
variable (P : System K)

def Cheap {d : J → ℝ} (hd : ∀ j, 0 ≤ d j) (hk : 0 < κ) (U : Test K A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ {w : FinPlace K}, w.abv (discr K) = 1 →
    B ≤ log w.resPrime.val → ∀ (F : AuxRows K I w.resPrime) (T : Test K A),
    P.C.cost (T + Y.star F hd hk + U) ≤ P.C.cost (T + Y.star F hd hk) + ε / log w.resPrime.val

theorem zero_cheap : Y.Cheap P hd hk 0 := by
  intro ε hε
  refine ⟨0, fun {w} _ _ _ _ => ?_⟩
  rw [add_zero]
  exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos w.resPrime).le)

theorem insert_cheap {U V : Test K A} (hu : Y.Cheap P hd hk U) (hv : Y.Cheap P hd hk V) :
    Y.Cheap P hd hk (U + V) := by
  intro ε hε
  obtain ⟨B,hB⟩ := hu _ (half_pos hε)
  obtain ⟨C,hC⟩ := hv _ (half_pos hε)
  refine ⟨max B C, fun {w} hw hw' F T => ?_⟩
  have hu' := hB hw (le_trans (le_max_left ..) hw') F T
  have hv' := hC hw (le_trans (le_max_right ..) hw') F (T+U)
  rw [add_right_comm T U] at hv'
  rw [←add_assoc]
  linear_combination hu' + hv'

variable [Profiles] [IsGalois ℚ K]

theorem coordinate_cheap (ht : ∀ j, 0 ≤ Y.depth j) (j : J) (k : I j) :
    Y.Cheap P hd hk (Test.tap (Y.exactArg j k) (Y.depth j)) := by
  intro ε hε
  obtain ⟨B,hB⟩ := residue_increment Y.cut P (Y.exactArg j k).typed (ht j) hε
  refine ⟨B, fun {w} hw hw' F T => hB hw hw' Fintype.card_pos
    (by rw [← Nat.card_eq_fintype_card]; exact pow_card_eq_one') (fun σ => (F.cover j σ).scale hk) _ ?_⟩
  intro L W x hx σ i
  rw [Test.read_add, World.sees_sup] at hx
  exact Y.recover_all F hd hk hx.2 j σ i k

theorem cold_gap (ht : ∀ j, 0 ≤ Y.depth j) (T : Test K A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {w : FinPlace K}, w.abv (discr K) = 1 → B ≤ log w.resPrime.val →
      ∀ F : AuxRows K I w.resPrime,
        (P.C.cost (T + Y.direct 0) - P.C.cost (T + Y.star F hd hk)) * log w.resPrime.val ≤ ε := by
  have cheap : Y.Cheap P hd hk (Y.direct 0) := by
    simp only [direct, Pi.zero_apply, sub_zero]
    refine Finset.sum_induction _ _ (fun _ _ h g => Y.insert_cheap hd hk P h g)
      (Y.zero_cheap hd hk P) fun j _ => ?_
    exact Finset.sum_induction _ _ (fun _ _ h g => Y.insert_cheap hd hk P h g)
      (Y.zero_cheap hd hk P) fun k _ => Y.coordinate_cheap hd hk P ht j k
  obtain ⟨B,hB⟩ := cheap ε hε
  refine ⟨B, fun {w} hw hw' F => (le_div_iff₀ (prime_log_pos w.resPrime)).mp ?_⟩
  rw [sub_le_iff_le_add']
  refine le_trans ?_ (hB hw hw' F T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end Family
#print axioms Family.cold_gap
end ErdosWoods.Comparison.Orders.Discount
