import OrdersCarry
import OrdersCommon

/-!
# Separate marker measurements, in the same bands as a joint profile

A channel is one arithmetic coordinate in the independent list of
observations. It can occur in many bands and at many slots. Repetition
at one slot is measured by the positive order assigned to it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
variable {n : ℕ}

structure Channels (R : Panels (v := v) P α) (γ J : Type) where
  index : α → γ → Finset J
  slot : J → Jets.Slot v.resPrime K
  depth : α → γ → J → ℕ
  inj : ∀ a ∈ R.parts, ∀ i, Set.InjOn slot (index a i)
  pos : ∀ a ∈ R.parts, ∀ i, ∀ j ∈ index a i, 0 < depth a i j

namespace Channels
variable (U : Channels R γ J)

def marker (T : Frame Z.series P b) (I : Sector) (t : α → ℝ) (i : γ) :=
  R.parts.sup fun a => aligned T I (U.depth a i) (U.index a i) U.slot
    (Strip.rect b (R.band a) (t a))

def separate [Fintype γ] (T : Frame Z.series P b) (I : Sector) (t : α → ℝ) :=
  bundle (fun i => (U.marker T I t i).pull T.lit)

def Covers (b : Budget v.resPrime) : Prop :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i,
    (U.slot j).1 ≤ b.shifts ∧ 2*U.depth a i j ≤ b.n

theorem marker_le (T : Frame Z.series P b) (I : Sector) (t : α → ℝ) (i : γ) :
    U.marker T I t i ≤ T.F I (R.parts.sup fun a => Strip.rect b (R.band a) (t a)) := by
  refine Finset.sup_le fun a ha => le_trans (below T I) ?_
  exact T.F_mono I (Finset.le_sup (f := fun a => Strip.rect b (R.band a) (t a)) ha)

theorem scalar_sum {α : Type} {S : Finset α} {w : α → Strip b} (T : Frame Z.series P b) (I : Sector)
    {A : α → BProbe Z.series I T.X} (h : ∀ a ∈ S, A a ≤ T.F I (w a))
    (hd : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Disjoint (w a) (w c)) :
    (S.sup A).cap = ∑ a ∈ S, (A a).cap := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hl := fun i (hi : i ∈ S) => h i (Finset.mem_insert_of_mem hi)
    have hu : ∀ i ∈ S, Disjoint (w a) (w i) :=
      fun i hi => hd a (Finset.mem_insert_self ..) i (Finset.mem_insert_of_mem hi)
        (fun he => ha (he.symm ▸ hi))
    have hm := fun i (hi : i ∈ S) j (hj : j ∈ S) =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hh := cap_modular (T.F I (w a)) (T.F I (S.sup w))
    rw [← T.F_sup, Frame.cap_F, Frame.cap_F, Frame.cap_F, Strip.area_sup (disjoint_sup hu)] at hh
    have hf : S.sup A ≤ T.F I (S.sup w) :=
      Finset.sup_le fun i hi => (hl i hi).trans (T.F_mono I (Finset.le_sup hi))
    have hc := cap_mono (inf_le_inf (h a (Finset.mem_insert_self ..)) hf)
    rw [Finset.sup_insert,Finset.sum_insert ha,← ih hl hm]
    linarith only [hh,hc,cap_nonneg (A a ⊓ S.sup A), cap_modular (A a) (S.sup A)]

variable [Fintype γ] [LinearOrder J]

def area (a : α) : ℝ := ∑ i, total (U.depth a i) (U.index a i)

def fee (a : α) : ℝ := ∑ i, contacts P (U.depth a i) (U.index a i) U.slot

theorem independent (T : Frame Z.series P b) (I : Sector)
    {t : α → ℝ} (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : U.Covers b) (hu : ∀ a ∈ R.parts, ∀ i,
      contacts P (U.depth a i) (U.index a i) U.slot ≤ (R.band a).lo * t a) :
    (U.separate T I t).cap =
      ∑ a ∈ R.parts, (U.area a * ((R.band a).len * t a) - (R.band a).width * U.fee a) := by
  let w := fun a => Strip.rect b (R.band a) (t a)
  have simple : (R.parts.sup w).Simple :=
    ⟨R.base,R.period,on_sup fun a ha => (hf a ha).onBand.mono (R.under a ha)⟩
  have disj : ∀ a ∈ R.parts, ∀ c ∈ R.parts, a ≠ c → Disjoint (w a) (w c) :=
    fun a ha c hc hne => (hf a ha).onBand.disjoint (hf c hc).onBand (R.apart a ha c hc hne)
  rw [separate,cap_bundle]
  simp only [area,fee,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := R.parts)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.cap_lit simple (U.marker_le T I t i),marker,scalar_sum T I (w := w)
    (A := fun a => aligned T I (U.depth a i) (U.index a i) U.slot (w a))
    (fun _ _ => below T I) disj]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [capacity T I (fun j hj => (hc a ha i j hj).1) (U.inj a ha i) (U.pos a ha i)
    (fun j hj => (hc a ha i j hj).2) (high_rect (hf a ha) (hu a ha i)), (hf a ha).area]

end Channels
#print axioms Channels.independent
end ErdosWoods.Comparison.Orders.Jet
