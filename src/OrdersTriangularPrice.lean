import OrdersChannelSlots

/-!
# Filtered overlap from independent channel orders

Each panel may have its own triangularization. All use the same packet
rows and flag matrix, and the flag taps are charged just once.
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

namespace Channels
variable (U : Channels R γ J) [Fintype γ]
open ErdosWoods.Comparison.Orders.Filtration
variable {β : Type} [LinearOrder β] [Fintype β] {N : β → ℕ}
variable {E : γ → Column N → 𝓞 K}
variable {S : α → Finset (Jets.Slot v.resPrime K)} {t : α → ℝ}

variable {F : Matrix (Column N) (Column N) (𝓞 K)} {d : Column N → ℝ}
variable {u : α → ℝ}


/-- Arithmetic data in one band. The claimed gain need only be a lower
bound on the volume of the leading restrictions less the determinant loss. -/
def Triangulated (E : γ → Column N → 𝓞 K)
    (F : Matrix (Column N) (Column N) (𝓞 K)) (d : Column N → ℝ)
    (b : Budget v.resPrime) (a : α) (t u : ℝ) (S : Finset (Jets.Slot v.resPrime K)) : Prop :=
  ∃ (H : β → Stage P) (c : 𝓞 K) (n : ℕ) (C : Stage.Lifts N H S c E (U.orderAt a)),
    F = Stage.gauges N H ∧ c ≠ 0 ∧ (∀ s ∈ S, s.1 ≤ b.shifts) ∧ 2*n ≤ b.n ∧
    (∀ i, ∀ j ∈ U.index a i, U.depth a i j ≤ n) ∧
    Nonempty (Stage.Windows N H S (R.band a) c d (Strip.rect b (R.band a) t)) ∧
    u ≤ C.gain n

theorem triangular_band (T : Frame Z.series P b) (I : Sector) {a : α} (ha : a ∈ R.parts)
    (hs : U.Enclosed S)
    (hf : (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : U.Triangulated E F d b a (t a) (u a) (S a)) :
    (Stage.Lifts.original T I (S a) E (U.orderAt a)
      (Strip.rect b (R.band a) (t a))).defect
      (listen I (Column N) (v.resPrime.val^b.n) F d) ≤
      U.area a * ((R.band a).len * t a) - (R.band a).width * u a := by
  obtain ⟨H,c,n,C,rfl,hc,hj,hn,hd,⟨W⟩,hg⟩ := hc
  have hw := fun s (_ : s ∈ S a) => U.order_bound ha hd s
  have hm := Stage.sum_mass C hw (fun k => (W.ready k).in_slots)
  rw [U.order_area (hs a ha)] at hm
  rw [hm,← hf.area]
  refine (C.triangular_price T I W hc hj hf.onBand hn hw).trans
    (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_left hg (R.band a).width_pos.le

theorem triangular_joint (T : Frame Z.series P b) (I : Sector)
    (hs : U.Enclosed S)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : ∀ a ∈ R.parts, U.Triangulated E F d b a (t a) (u a) (S a)) :
    ((U.separate T I t).pull (packet (v.resPrime.val^b.n) E)).defect
      (listen I (Column N) (v.resPrime.val^b.n) F d) ≤
      ∑ a ∈ R.parts, (U.area a * ((R.band a).len * t a) - (R.band a).width * u a) := by
  let Q := listen (L:=Z.series) I (Column N) (v.resPrime.val^b.n) F d
  have hQ : (R.parts.sup fun _ => Q) ≤ Q := Finset.sup_le fun _ _ => le_rfl
  refine (defect_mono (U.staged T I t E hs) hQ).trans ((defect_finset_sup _ _ _).trans ?_)
  exact Finset.sum_le_sum fun a ha =>
    U.triangular_band (u:=u) (t:=t) T I ha hs (hf a ha) (hc a ha)

variable [LinearOrder J]

theorem triangular_overlap (T : Frame Z.series P b) (I : Sector)
    (hs : U.Enclosed S)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : ∀ a ∈ R.parts, U.Triangulated E F d b a (t a) (u a) (S a))
    (hb : U.Covers b) (hu : ∀ a ∈ R.parts, ∀ i,
      contacts P (U.depth a i) (U.index a i) U.slot ≤ (R.band a).lo * t a) :
    ∑ a ∈ R.parts, (R.band a).width * (u a - U.fee a) ≤
      (common (U.separate T I t) (listen I (Column N) (v.resPrime.val^b.n) F d)
        (packet (v.resPrime.val^b.n) E)).cap := by
  refine le_trans ?_ (common_cap _ _ _)
  rw [U.independent T I hf hb hu]
  refine le_trans ?_ (sub_le_sub_left (U.triangular_joint T I hs hf hc) _)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a _ => le_of_eq (by ring)

#print axioms triangular_overlap
end Channels
end ErdosWoods.Comparison.Orders.Jet
