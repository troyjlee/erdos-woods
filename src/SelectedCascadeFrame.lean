module
public import OAI.NumberTheory.Beal.WindowPrice.Candidate
public import OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
public import OAI.NumberTheory.Beal.WindowPrice.Reduce
import all OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
import all OAI.NumberTheory.Beal.WindowPrice.Reduce
/-! Retaining the actual frame in OpenAI's WindowPrice.Reduce argument.
The induction below is adapted from Frame.reduce in that module. -/
public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Filter ProbeCalculus Topology
variable {K : Type} [Field K] [NumberField K]
private lemma frame_complete [Profiles] (F : Frame K)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (t : Test K A), t.Literal → F.OK t) :
    ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), F.OK t := by
  intro X _ _ A t
  induction he : (fuel t) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact h t hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · refine ok_exact F t' a d ha (fun m => ih _ ?_ _ rfl)
      simp [← he, fuel_run, weight, ha]
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      refine ok_grow F t' a d s hi (ih _ ?_ _ rfl)
      simpa [← he, fuel_run, weight, fuel_pull, grow] using hg


theorem keep [Profiles] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
    (v : FinPlace K) (h : Z.WindowProtocol) :
    ∃ P : WindowPrice.System K, P.C = (Pool.frame Z v).C ∧ P.W = (Pool.frame Z v).W := by
  have ht : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A),
      (Pool.frame Z v).OK t := frame_complete (Pool.frame Z v) fun _ => Pool.literal Z v h
  let F := Pool.frame Z v

  exact ⟨{ C := F.C
           W := F.W
           v₀ := F.v₀
           C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun hu => (ht _).same i hu⟩)
             (fun _ => rfl)
           W_transfer := F.warm
           C_scale := fun hg t => (ht t).hom hg
           dom := fun v _ hk _ hu => (ht _).dom v hk hu
           pf := fun hk _ _ hu => (ht _).pf hk hu },rfl,rfl⟩

#print axioms keep
end ErdosWoods.Comparison.Orders.Cascade
