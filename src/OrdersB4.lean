import OrdersPortal

/-!
# Simultaneous overlap above a prefix, for independent orders

This gives the lower bound needed for the exchange. The proof works on
the actual arithmetic alphabet. The low resolution ℓ depends on the
orders and low apertures, and is chosen before the prefix, ultrafilter,
sector, frame and high apertures. Orders need not agree on distinct
slots or on distinct channels.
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

theorem finite_precision (t : α → ℝ) : ∃ ℓ, U.Reads t ℓ := by
  let e (a : α) (j : J) : ℕ :=
    ⌈(R.band a).hi * t a / threshold v.resPrime (U.slot j).1⌉₊
  let m (a : α) (i : γ) := (U.index a i).sup fun j => e a j * U.depth a i j
  refine ⟨R.parts.sup fun a => Finset.univ.sup (m a), ?_⟩
  intro a ha i j hj
  refine ⟨e a j, (div_le_iff₀ (threshold_pos _ _)).mp (Nat.le_ceil _), ?_⟩
  exact le_trans (Finset.le_sup (f:=fun j => e a j * U.depth a i j) hj)
    (le_trans (Finset.le_sup (f:=m a) (Finset.mem_univ i))
      (Finset.le_sup (f:=fun a => Finset.univ.sup (m a)) ha))

variable [LinearOrder J]

theorem above_prefix (T : Frame Z.series P b) (I : Sector) (n : ℕ)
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
    (hae : ∀ a ∈ R.parts, U.area a = volumeWeight (R.main a) (R.offset a) n)
    {D H : ℝ} (hD : 0 ≤ D) (hd' : ∀ i, d i ≤ H) (hDH : D ≤ H)
    (ht' : ∀ a ∈ R.parts, t a ≤ D)
    (hg : ∀ a ∈ R.parts, (Strip.rect b (R.band a) H).Flat (R.band a) H)
    {ℓ : ℕ} (hr : U.Reads t ℓ) (hm : ℓ ≤ b.n)
    (q : ℕ) [NeZero q] (hq : U.Fits (q : 𝓞 K) t (fun _ => H))
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ b.n ∣ N) :
    ∑ a ∈ R.parts, (R.band a).width * (R.charge B z x n a - U.fee a) ≤
      (portal q hN (pow_dvd_pow v.resPrime.val hm) E (rho n A) d H D
        (U.separate T I (fun _ => H))).cap -
      H * Real.log (Nat.card (Operands K γ (Rows n) q)) := by
  refine le_trans (U.overlap T I n A B ha hb s z ht hn d hd hz x hx t hf hu hs hp
    hc hc' E he hae) ?_
  exact portal_gain q hN (pow_dvd_pow v.resPrime.val hm) E (rho n A) d hD hDH hd hd'
    _ _ (U.ceiling T I (hD.trans hDH) (fun a h => (hg a h).ceil))
    (U.ceiling T I hD (fun a h => (hf a h).ceil.mono (ht' a h)))
    (U.high T I hf hg (fun a h => (ht' a h).trans hDH) hc hq) (U.limited T I hf hc hr)

end Channels
#print axioms Channels.finite_precision
#print axioms Channels.above_prefix
end ErdosWoods.Comparison.Orders.Jet
