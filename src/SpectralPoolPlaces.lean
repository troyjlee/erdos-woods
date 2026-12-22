import SpectralPrimePool
import OrdersRuns

/-!
# All residue places of each auxiliary prime with exact total log cardinality
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary.Pool
open NumberField Finset Module Real Filter
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
open scoped Classical
variable {I : Type} [Fintype I] {G : ℕ} (P : Pool I G)
  (K : Type) [Field K] [NumberField K]

abbrev factors (i : Fin (G^2) × I) :=
  Classical.choice (low_exists (K:=K) (P.Q i).property.one_lt)

abbrev Places := (i : Fin (G^2) × I) × (P.factors K i).ι

def atPlace (j : P.Places K) := (P.factors K j.1).v j.2

theorem rational (j : P.Places K) :
    (P.atPlace K j).resPrime.val = (P.Q j.1).val :=
  Tree.Sites.low_base _ (P.Q j.1).property j.2

theorem places_injective : Function.Injective (P.atPlace K) := by
  intro i j h
  have he : i.1 = j.1 := by
    apply P.Q.injective
    apply Subtype.ext
    rw [←P.rational K i,←P.rational K j,h]
  obtain ⟨i,u⟩ := i
  obtain ⟨j,w⟩ := j
  change i = j at he
  subst j
  exact congrArg (Sigma.mk _) ((P.factors K i).inj h)

theorem prime_safe (hg : (discr K).natAbs ≤ G) (i : Fin (G^2) × I) :
    ¬ ((P.Q i).val:ℤ) ∣ discr K := by
  rw [Int.natCast_dvd]
  exact fun hd => (hg.trans_lt (P.large i)).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hd)

theorem total_length (hg : (discr K).natAbs ≤ G) (i : Fin (G^2) × I) :
    ∑ j : (P.factors K i).ι, log (Fintype.card (Res (P.atPlace K ⟨i,j⟩))) =
      (finrank ℚ K:ℝ) * log (P.Q i).val :=
  Tree.Sites.single_length _ (P.Q i).property (P.prime_safe K hg i) 1

#print axioms total_length

end ErdosWoods.Comparison.Orders.Auxiliary.Pool
