module
public import OAI.NumberTheory.Beal.WindowPrice.Reduce
import all OAI.NumberTheory.Beal.WindowPrice.Reduce

/-!
# Reduction to literal taps with a fixed joint charge

We use the tap growth and approximation lemmas in OpenAI's
`WindowPrice.Reduce`. Pulling back the external test to the larger
alphabet preserves its extra fee. The charge for the designated
windows stays fixed throughout the induction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Context
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone Filter ProbeCalculus OAI.NumberTheory.Transcendence.Arith Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
    {A : Env X} (P : WindowPrice.System K) {κ : ℝ} (hk : 0 < κ) {c : ℝ}

@[expose] public def Bound (P : WindowPrice.System K) (κ : ℝ) (t : Test K A) (c : ℝ) :=
  ∀ {V : Finset (FinPlace K)}, t.Covered V →
    ∑ v ∈ V, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤
      P.C.cost (t.discount κ) - P.C.cost t + c

variable [Profiles]

include hk in
private theorem finite_tap (t : Test K A) (a : Tap K A) (h : ℝ) [NeZero a.m]
    {J' T : Sector} (s : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    (ih : Bound P κ (t.pull Env.local_fst + Test.tap (grow a s hi) h) c) :
    Bound P κ (t + Test.tap a h) c := by
  intro V ht
  have hp := ih (V:=V) (by simpa [Test.Covered,all_pull] using ht)
  have he (v : FinPlace K) := grow_cost a s hi (P.W_transfer v hk) t h
  rw [grow_cost a s hi P.C_transfer] at hp
  simp only [he,add_sub_add_right_eq_sub] at hp
  simp only [map_add,Test.tap,Test.discount_run,Cmd.discount,mul_zero,sub_zero,
    discount_pull] at hp ⊢
  rw [grow_cost a s hi P.C_transfer] at hp
  simpa only [add_sub_add_right_eq_sub] using hp

include hk in
private theorem exact_tap (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0)
    (ih : ∀ n : ℕ, Bound P κ (t + Test.tap {a with m := n+1} h) c) :
    Bound P κ (t + Test.tap a h) c := by
  intro V ht
  have pc := tap_limit P.C_transfer t a h ha
  have lhs := tendsto_finsetSum V fun v _ =>
    (pc.sub (tap_limit (P.W_transfer v hk) t a h ha)).const_mul v.place.weight
  have hx := tap_limit P.C_transfer (t.discount κ) a h ha
  simp only [map_add,Test.tap,Test.discount_run,Cmd.discount,mul_zero,sub_zero]
  refine le_of_tendsto_of_tendsto' lhs ((hx.sub pc).add_const c) fun n => ?_
  simpa only [map_add,Test.tap,Test.discount_run,Cmd.discount,mul_zero,sub_zero] using
    ih n (V:=V) (by simpa [Test.Covered] using ht)

include hk in
public theorem extend
    (Tag : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}, Test K A → ℝ → Prop)
    (lift : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A} {c : ℝ},
      Tag t c → ∀ {Y : Type} [Finite Y] [Nonempty Y] (E : Env Y),
        Tag (t.pull (Env.local_fst (B := E))) c)
    (initial : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}
      {c : ℝ}, Tag t c → ∀ E : Test K A, E.Literal →
        Bound P κ (t + E) (c + κ * E.fee))
    {t : Test K A} (ht : Tag t c) (E : Test K A) :
    Bound P κ (t + E) (c + κ * E.fee) := by
  induction he : (fuel E) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : E.Literal
    · exact initial ht E hl
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add,add_comm] at ht'
    change E = t' + Test.tap a d at ht'
    subst E
    rw [←add_assoc]
    by_cases ha : a.m = 0
    · refine exact_tap P hk (t+t') a d ha fun m => ?_
      intro V
      have hx := ih (V:=V) _ (by simp [←he,fuel_run,weight,ha]) ht (t'+Test.tap {a with m:=m+1} d) rfl
      simpa [add_assoc] using hx
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, s, hi, hg⟩ := grow_sector a.cut.le (fun e => hbad ⟨ha,e⟩)
      apply finite_tap P hk (t+t') a d s hi
      intro V
      have hx := ih (V:=V) _ (by simpa [←he,fuel_run,weight,fuel_pull,grow] using hg)
        (lift ht (Env.atom T (ModO K a.m))) (Test.pull Env.local_fst t' + Test.tap (grow a s hi) d) rfl
      simpa [map_add,add_assoc,fee_left] using hx

#print axioms extend
end ErdosWoods.Comparison.Orders.Context
