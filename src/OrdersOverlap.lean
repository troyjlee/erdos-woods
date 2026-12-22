import OrdersPacket

/-!
# Local packet overlap

The valuation of the common part equals at least the cancellation between
the predicted joint loss and the separately priced channels. The large
strip heights cancel without passing to a limit.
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
variable (U : Channels R γ J) [Fintype γ] [LinearOrder J]

theorem overlap (T : Frame Z.series P b) (I : Sector) (n : ℕ)
    (A : Pairing (𝓞 K)) (B : Pairing P.R)
    (ha : A.map P.of * B = 1) (hb : B * A.map P.of = 1)
    (s : Jets.Slot v.resPrime K) (z : α → Fin 2 → P.R)
    (ht : ∀ a ∈ R.parts, ∀ k, P.isTeich (z a k))
    (hn : ∀ a ∈ R.parts, ∀ k, z a k ≠ 0)
    (d : Rows n → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hz : ∀ a ∈ R.parts, ∀ k : Rows n, P.w s (monomial (z a) k) ≤ (R.band a).lo * d k)
    (x : α → ℝ) (hx : ∀ a ∈ R.parts, ∃ N y,
      History P (R.moved B z a) (R.main a) N (x a) y)
    (t : α → ℝ)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hu : ∀ a ∈ R.parts, R.charge B z x n a ≤ (R.band a).lo * t a)
    (hs : ∀ a ∈ R.parts, ∀ i ∈ R.main a ++ R.offset a, i.1 ≤ b.shifts)
    (hp : ∀ a ∈ R.parts, R.precisionNeeded n a ≤ b.n)
    (hc : U.Covers b) (hc' : ∀ a ∈ R.parts, ∀ i,
      contacts P (U.depth a i) (U.index a i) U.slot ≤ (R.band a).lo * t a)
    (E : γ → Rows n → 𝓞 K) (he : U.Assigned E)
    (hae : ∀ a ∈ R.parts, U.area a = volumeWeight (R.main a) (R.offset a) n) :
    ∑ a ∈ R.parts, (R.band a).width * (R.charge B z x n a - U.fee a) ≤
      (common (U.separate T I t) (listen I (Rows n) (v.resPrime.val^b.n) (rho n A) d)
        (packet (v.resPrime.val^b.n) E)).cap := by
  refine le_trans ?_ (common_cap _ _ _)
  have hle := (defect_mono (U.joint T I t E he hs hp) (le_refl
    (listen I (Rows n) (v.resPrime.val^b.n) (rho n A) d))).trans
      (R.tapped T I n A B ha hb s z ht hn d hd hz x hx t hf hu hs hp)
  rw [U.independent T I hf hc hc']
  refine le_trans ?_ (sub_le_sub_left hle _)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun a h => le_of_eq (by rw [hae a h]; ring)

end Channels
#print axioms Channels.overlap
end ErdosWoods.Comparison.Orders.Jet
