import OrdersSweepTariff

/-!
# Sweeping many coordinates in a prescribed partial order
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Finset
open NumberField Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y]
  {I : Sector} {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X}
  {R Z : Type} [Fintype R] [Fintype Z] {U : Reading L E}


omit [Fintype Z] in
theorem aggregate (f : Z → Reading L E) (price : Z → ℝ)
    (hstep : ∀ i W, U ≤ W → (W ⊔ f i).cost ≤ W.cost + Asymptotic.const u (price i))
    (S : Finset Z) :
    (U ⊔ S.sup f).cost ≤ U.cost + Asymptotic.const u (∑ i ∈ S, price i) := by
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sup_insert,sup_comm (f i),← sup_assoc,Finset.sum_insert hi,add_comm (price i),
      map_add,← add_assoc]
    exact (hstep i _ le_sup_left).trans (add_le_add_left ih _)

variable {f : R → Z → Reading L E} {p : R → Finset R} {idx : R → ℕ}
    {price : R → ℝ}

omit [Fintype R] in
theorem ordered (hp : ∀ i, ∀ j ∈ p i, idx j < idx i)
    (hstep : ∀ i k W, U ≤ W → (∀ j ∈ p i, f j k ≤ W) →
      (W ⊔ f i k).cost ≤ W.cost + Asymptotic.const u (price i))
    (S : Finset R) (hs : ∀ i ∈ S, p i ⊆ S) :
    (U ⊔ S.sup (fun i => univ.sup (f i))).cost ≤ U.cost +
      Asymptotic.const u (∑ i ∈ S, Fintype.card Z * price i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image idx hn
    have hrem (i : R) (hi : i ∈ S) : p i ⊆ S.erase a := by
      intro j hj
      exact mem_erase.mpr ⟨ne_of_apply_ne idx ((hp i j hj).trans_le (hmax i hi)).ne,
        hs i hi hj⟩
    have hl := ih _ (erase_ssubset ha) (fun i hi => hrem i (mem_of_mem_erase hi))
    let f' := fun i => univ.sup (f i)
    let W := U ⊔ (S.erase a).sup f'
    have ht : (W ⊔ f' a).cost ≤ W.cost +
        Asymptotic.const u (Fintype.card Z * price a) := by
      have H (k : Z) (V : Reading L E) (hv : W ≤ V) (j : R) (hj : j ∈ p a) :
          f j k ≤ V :=
        (le_sup (f:=f j) (mem_univ k)).trans
          ((le_sup (f:=f') (hrem a ha hj)).trans (le_sup_right.trans hv))
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        (aggregate (U:=W) (f a) (fun _ => price a) (fun k V hv =>
          hstep a k _ (le_sup_left.trans hv) (H k V hv)) univ)
    rw [←insert_erase ha,Finset.sup_insert,sup_comm (univ.sup (f a)),←sup_assoc,
      Finset.sum_insert (notMem_erase _ _),add_comm ((Fintype.card Z:ℝ)*price a),
      map_add,←add_assoc]
    exact ht.trans (add_le_add_left hl _)

#print axioms ordered
end ErdosWoods.Comparison.Orders.Tree.Sweep
