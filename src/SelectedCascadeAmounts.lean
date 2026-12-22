import SelectedCascadeScaling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-!
# Bounds on corrected prices

Working over the extended reals with only a bottom element
allows for identically vanishing cut tensors at some places.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}

def amt (S : Gauss.System i) (p : PriceAt S.B) (L : Layout Plane X)
    (T : X → A) : WithBot ℝ := p.price.val L (S.arena.emb ∘ T)

variable {p : PriceAt S.B}

@[simp] theorem amt_zero : amt S p L (0:X → A) = ⊥ := by
  have h : S.arena.emb ∘ (0:X → A) = 0 := by ext; simp
  simp [amt,h]

theorem amt_coe (h : T ≠ 0) : amt S p L T =
    (p.price.real L (S.arena.emb ∘ T) : ℝ) := by
  refine p.price.val_eq_real _ ?_
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x,(map_ne_zero_iff _ S.arena.emb.injective).mpr hx⟩

theorem cold_smul {a : A} (ha : a ≠ 0) :
    amt S S.cold L (a • T) = amt S S.cold L T := by
  have h : S.arena.emb ∘ (a • T) = S.arena.emb a • (S.arena.emb ∘ T) := by ext; simp
  rw [amt,h,S.cold.price.val_smul,S.cold_emb,trivAV_eq_one ha,logBot_one,zero_add]
  rfl

theorem cold_smul_le (a : A) :
    amt S S.cold L (a • T) ≤ amt S S.cold L T := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (cold_smul ha).le

theorem thermal_smul {v t} (u : S.Ω v t) (ht : 0 < t) {a : K} (ha : a ≠ 0) :
    amt S (S.lab u) L (i a • T) = ↑(t * log (v.abv a)) + amt S (S.lab u) L T := by
  have h : S.arena.emb ∘ (i a • T) = S.arena.emb (i a) • (S.arena.emb ∘ T) := by ext; simp
  rw [amt,h,(S.lab u).price.val_smul,S.av_base ht,logBot_of_ne_zero
    (rpow_pos_of_pos (v.abv.pos ha) t).ne', log_rpow (v.abv.pos ha)]
  rfl

theorem amt_dom (hs : Core S) {v t} (u : S.Ω v t) (h : ∀ x, IsIntegral ℤ (T x)) :
    amt S (S.lab u) L T ≤ amt S S.cold L T := by
  by_cases he : T = 0
  · simp [he]
  rw [amt_coe he,amt_coe he,WithBot.coe_le_coe]
  exact hs.dom u L h

theorem amt_add (hs : s.Nonempty) (hL : L.supp ⊆ s) (U : X → A) :
    amt S p L (T + U) ≤ max (amt S p L T) (amt S p L U) + ↑(Flat.width s * log 2) := by
  have h : S.arena.emb ∘ (T + U) = S.arena.emb ∘ T + S.arena.emb ∘ U := by ext; simp
  rw [amt,h]
  exact p.price.val_add_le hs hL _ _

theorem amt_neg : amt S p L (-T) = amt S p L T := by
  have h : S.arena.emb ∘ (-T) = (-1:S.B) • (S.arena.emb ∘ T) := by ext; simp
  rw [amt,h,p.price.val_smul]
  simp [amt]

theorem amt_sum {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {U : I → X → A} {b : ℝ} (h : ∀ j, amt S p L (U j) ≤ ↑b) :
    amt S p L (∑ j, U j) ≤ ↑(b + Flat.width s * log (Fintype.card I)) := by
  have e : S.arena.emb ∘ (∑ j, U j) = ∑ j, S.arena.emb ∘ U j := by
    ext; simp [Finset.sum_apply]
  rw [amt,e,WithBot.coe_add]
  exact p.price.val_sum_le hs hL h

theorem amt_survive (hs : s.Nonempty) (hL : L.supp ⊆ s) {b c : ℝ}
    {U : X → A} (hT : amt S p L T = ↑b) (hU : amt S p L U ≤ ↑c)
    (gap : c + Flat.width s * log 2 < b) :
    ↑(b - Flat.width s * log 2) ≤ amt S p L (T-U) := by
  have h := amt_add (p:=p) (T:=T-U) hs hL U
  rw [sub_add_cancel,hT] at h
  rcases le_total (amt S p L (T-U)) (amt S p L U) with ha|ha
  · rw [max_eq_right ha] at h
    have := h.trans (add_le_add_left hU _)
    rw [← WithBot.coe_add,WithBot.coe_le_coe] at this
    exact (gap.not_ge this).elim
  rw [max_eq_left ha] at h
  have := add_le_add_left h (↑(-(Flat.width s * log 2)) : WithBot ℝ)
  simpa only [sub_eq_add_neg,WithBot.coe_add,add_assoc,← WithBot.coe_add,
    add_neg_cancel,WithBot.coe_zero,add_zero] using this

end ErdosWoods.Comparison.Orders.Cascade
