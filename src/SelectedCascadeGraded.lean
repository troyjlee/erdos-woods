import OAI.NumberTheory.Beal.Sensor.Account
/-! Ordered side information. A new probe need only be readable from the base
    and the previously paid probes, including when some payments are ties. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {ν : Type} [Fintype ν] (base : Read L A)
    (rise cap : ν → Read L A) (fee : ν → Asymptotic u) (rank : ν → ℝ)

theorem graded_ub (h : ∀ i, (rise i).UB (cap i) (fee i))
    (k : ∀ i, cap i ≤ base ⊔ (univ.filter (fun j => rank j < rank i)).sup rise) :
    (base ⊔ univ.sup rise).UB base (∑ i, fee i) := by
  suffices ∀ U : Finset ν, (∀ i ∈ U, ∀ j, rank j < rank i → j ∈ U) →
      (base ⊔ U.sup rise).UB base (∑ i ∈ U, fee i) from this _ fun _ _ _ _ => mem_univ _
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with e|he
    · subst U
      simpa using Read.ub_refl base
    obtain ⟨i, hi, hmax⟩ := exists_max_image U rank he
    have hV : ∀ a ∈ U.erase i, ∀ j, rank j < rank a → j ∈ U.erase i := by
      intro a ha j hj
      have ka := (mem_erase.mp ha).2
      exact mem_erase.mpr ⟨ne_of_apply_ne rank (ne_of_lt (hj.trans_le (hmax _ ka))), hU a ka j hj⟩
    have hcap : cap i ≤ base ⊔ (U.erase i).sup rise := by
      refine (k i).trans (sup_le_sup le_rfl (sup_mono ?_))
      intro a ha
      have h' := (mem_filter.mp ha).2
      exact mem_erase.mpr ⟨ne_of_apply_ne rank (ne_of_lt h'), hU _ hi _ h'⟩
    have step := ((h i).sup_left (base ⊔ (U.erase i).sup rise)).mono le_rfl
      (sup_le le_rfl hcap)
    have tot := step.trans (ih (U.erase i) (erase_ssubset hi) hV)
    rw [add_sum_erase _ _ hi, sup_assoc, sup_comm _ (rise i), ← Finset.sup_insert, insert_erase hi] at tot
    exact tot

#print axioms graded_ub
end ErdosWoods.Comparison.Orders.Cascade
