import SelectedCascadeLadder
/-! Combining active and passive capacities in a single account. -/
set_option autoImplicit false
set_option maxHeartbeats 330000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}


namespace Ladder
variable (C : Ladder R Δ)
variable [Profiles] [Bose]

def rent (_R : S.Run T L) (d : D) :=
  ∑ a : P.Piece d, toll L a.val (S.curve T d a).resid

omit [Finite X] [Nonempty X] in
theorem due (d : Δ) :
    ∑ j, C.recordFee (d,j) ≤ rent R d := by
  let H := C.grants d
  have h := Pad.charge L (P.sector d) H
  rw [H.curve] at h
  refine le_trans (b := toll L (P.sector d) (S.curve T d (P.core d)).resid) h ?_
  rw [show P.sector d = (P.core d).val from H.all.symm]
  refine (single_le_sum (f := fun a : P.Piece d =>
    toll L a.val (S.curve T d a).resid) ?_ (mem_univ (P.core d)))
  intro a _
  exact (Probe.defect_nonneg _ _).trans (toll_resid L (Mux.Schedule.Run.focus P d a) (R.ok.curve d a)).le

omit [Finite X] [Nonempty X] in
theorem recordFee_le :
    ∑ a, C.recordFee a ≤ ∑ d ∈ Δ, rent R d := by
  rw [Fintype.sum_prod_type, ← sum_attach Δ (rent R)]
  exact sum_le_sum fun d _ => C.due d

theorem passive_le (d : D) :
    (R.send d (R.full d)).UB (seed R) (rent R d) := by
  have h : (R.send d (R.full d)).UB (R.send d (R.cap d)) (rent R d) := by
    refine Read.ub_finset_sup fun a _ => ?_
    exact (Probe.read_ub (R.mix_typed d) _ _).weaken
      (toll_resid L (Mux.Schedule.Run.focus P d a) (R.ok.curve d a)).le
  exact h.mono le_rfl ((le_sup_of_le_right (le_sup (f := fun i => R.send i (R.cap i))
    (mem_univ d))).trans R.cap_upper)

def passive (R : S.Run T L) (Δ : Finset D) :=
  (univ \ Δ).sup fun i => R.send i (R.full i)

def combined := seed R ⊔ univ.sup C.maxReq ⊔ passive R Δ

theorem charge (h : C.supplied) :
    C.combined.UB (seed R) R.excess := by
  have h₀ : (passive R Δ).UB (seed R) (∑ d ∈ univ \ Δ, rent R d) := by
    have t := Read.ub_finset_sup (d := univ \ Δ) (fun d _ => passive_le (R := R) d)
    exact t.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)
  refine ((C.upper h).sup h₀).mono le_rfl (sup_le le_rfl le_rfl) |>.weaken ?_
  have e := sum_sdiff (f := rent R) (subset_univ Δ)
  rw [add_comm] at e
  exact (add_le_add_left C.recordFee_le _).trans e.le

#print axioms charge

end Ladder
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
