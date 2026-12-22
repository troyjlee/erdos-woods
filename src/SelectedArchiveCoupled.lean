import SelectedArchiveAssigned
/-! # Exchange rebate from the channels of a full multiband packet

As in `OrdersRebate`, the exchange delivers the extra arithmetic prefix at
the cost of its missing quotient, less any common probe extracted from the mix. -/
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
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]
open Discount

variable {B : Exchange A} {S V : Test K A}

variable {x y : W.Val (fun _ => Inputs K γ r)}

/-- Information exposed by each pair of exchanged tests. -/
structure Coupled (U : Channels R γ J) (T : Frame Z.series P b) (W : World Z.series) (c : Cut)
    (d H : ℝ) (q : ℕ) (E : γ → r → 𝓞 K)
    (D : ℝ) (F : Matrix r r (𝓞 K)) (δ : r → ℝ)
    (x y : W.Val (fun _ => Inputs K γ r)) : Prop where
  basalX : accepts W c d 0 x
  basalY : accepts W c d 0 y
  prefixX : accepts W c (d+H) q x
  prefixY : accepts W c (d+H) q y
  rows : basisTaps W c d D F δ (x+y)
  start : Tapped W c d 0 (fun i ω => joined E (x i ω))
  request : U.Granted T W c (d+H) (fun i ω => joined E (x i ω))

namespace Channels

theorem rebate_each (U : Channels R γ J) (T : Frame Z.series P b)
    {E : γ → r → 𝓞 K}
    {D : ℝ} {F : Matrix r r (𝓞 K)} {δ : r → ℝ}
    {f g : X → Inputs K γ r} (hf : A.Typed c.I f) (hg : A.Typed c.I g)
    (hk : 0 < κ) (hd : 0 ≤ d) (hD : 0 ≤ D) (hH : D ≤ H) (hδ : ∀ i, 0 ≤ δ i)
    (hc : U.Covers b)
    (flat : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (d+H)).Flat (R.band a) (d+H))
    (h : v.resPrime.val ^ b.n ∣ N) (e : m ∣ v.resPrime.val ^ b.n)
    {M : ℕ} [NeZero M] (he : m ∣ M) (hN : M ∣ N)
    (hs : ∀ (W : World Z.series) (z : W.Val (fun _ => X × X)), B.Mixed Z S V W z →
      Coupled U T W c d H q E D F δ (fun i ω => f (z i ω).1) (fun i ω => g (z i ω).2))
    {gain : ℝ}
    (hx : gain ≤ (portal q h e E F δ H D (U.separate T c.J (fun _ => H))).cap -
      H * Real.log (Nat.card (Operands K γ r q))) :
    Rebate B S V Z (extra hg (q*M) (d+H))
      (c.J.mass * H * Real.log (Nat.card (Operands K γ r M))) (c.J.mass * gain) := by
  have hp := hD.trans hH
  let Q := portal q h e E F δ H D (U.separate T c.J (fun _ => H))
  have hw : Q ≤ hear c.J K γ r (Nat.mul_dvd_mul_left q hN) H :=
    (portal_le hD hH h e E F δ _).trans
      (hear_mono (Nat.mul_dvd_mul_left q he) _ hp le_rfl)
  refine ⟨assess A c d (samples (q*N) ∘ g) Q,?_,?_⟩
  · intro W z hz
    obtain ⟨ha,ha'⟩ := hz.assigned
    apply (sees_assess (hg.post (samples (q*N)))).mpr
    refine ⟨ha',?_⟩
    have p := hs W z hz
    exact portal_received (ha.typed (.of_forall fun _ => hf)) (ha.zero.map (fun _ => f))
      (ha'.typed (.of_forall fun _ => hg)) (ha'.zero.map (fun _ => g)) hd hp
      p.basalX p.basalY p.prefixX p.prefixY h e E
      (U.receives_each T hk hd hp hc flat p.start p.request) hD hδ p.rows
  · have k' := extra_price hg (dvd_mul_right q M) (Nat.mul_dvd_mul_left q hN) hd hp hw hx
    rwa [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne q))] at k'

end Channels
#print axioms Channels.rebate_each
end ErdosWoods.Comparison.Orders.Jet
