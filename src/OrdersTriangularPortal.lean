import OrdersTriangularPrice
import OrdersRebate

/-! # Triangular overlap for the exchanged probes above an arithmetic prefix -/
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


variable [LinearOrder J]

theorem triangular_portal (T : Frame Z.series P b) (I : Sector)
    (hs : U.Enclosed S)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : ∀ a ∈ R.parts, U.Triangulated E F d b a (t a) (u a) (S a))
    (hb : U.Covers b) (hu : ∀ a ∈ R.parts, ∀ i,
      contacts P (U.depth a i) (U.index a i) U.slot ≤ (R.band a).lo * t a)
    {D H : ℝ} (hD : 0 ≤ D) (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, d i ≤ H) (hDH : D ≤ H)
    (ht' : ∀ a ∈ R.parts, t a ≤ D)
    (hg : ∀ a ∈ R.parts, (Strip.rect b (R.band a) H).Flat (R.band a) H)
    {ℓ : ℕ} (hr : U.Reads t ℓ) (hm : ℓ ≤ b.n)
    (q : ℕ) [NeZero q] (hq : U.Fits (q : 𝓞 K) t (fun _ => H))
    {m : ℕ} [NeZero m] (hN : v.resPrime.val ^ b.n ∣ m) :
    ∑ a ∈ R.parts, (R.band a).width * (u a - U.fee a) ≤
      (portal q hN (pow_dvd_pow v.resPrime.val hm) E F d H D
        (U.separate T I (fun _ => H))).cap -
      H * Real.log (Nat.card (Operands K γ (Column N) q)) := by
  refine (U.triangular_overlap T I hs hf hc hb hu).trans ?_
  exact portal_gain q hN (pow_dvd_pow v.resPrime.val hm) E F d hD hDH hd hd'
    _ _ (U.ceiling T I (hD.trans hDH) (fun a h => (hg a h).ceil))
    (U.ceiling T I hD (fun a h => (hf a h).ceil.mono (ht' a h)))
    (U.high T I hf hg (fun a h => (ht' a h).trans hDH) hb hq) (U.limited T I hf hb hr)

#print axioms triangular_portal
end Channels
end ErdosWoods.Comparison.Orders.Jet
