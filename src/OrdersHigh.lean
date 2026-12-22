import OrdersOverlap

/-!
# Passing a packet through a prefix

The multiplier is common to all the channels. Allowance for it is
checked once per active slot. The low apertures and the precision needed
to observe their common part are independent of the multiplier.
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

def Fits (q : 𝓞 K) (t H : α → ℝ) : Prop :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i,
    P.ev (U.slot j) (P.of q) ≠ 0 ∧
    U.depth a i j * P.w (U.slot j) (P.of q) ≤ (R.band a).lo * (H a - t a)

theorem high (T : Frame Z.series P b) (I : Sector)
    {t H : α → ℝ} (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hg : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (H a)).Flat (R.band a) (H a))
    (h : ∀ a ∈ R.parts, t a ≤ H a) (hc : U.Covers b)
    {q : 𝓞 K} (hq : U.Fits q t H) :
    U.separate T I t ≤ (U.separate T I H).pull (times γ (v.resPrime.val^b.n) q) := by
  unfold separate times
  rw [bundle_diag]
  refine bundle_mono fun i => ?_
  rw [← T.lit_star]
  refine pull_mono _ ?_
  rw [marker,marker,Coeff.star_finset_sup]
  refine Finset.sup_mono_fun fun a ha => ?_
  rw [aligned,aligned,Coeff.star_finset_sup]
  refine Finset.sup_mono_fun fun j hj => ?_
  obtain ⟨hs,hj'⟩ := hc a ha i j hj
  obtain ⟨hne,hw⟩ := hq a ha i j hj
  exact carry T I hs hj' hne (aperture (hf a ha) (hg a ha)
    (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg _ _)) (h a ha) hw)

theorem ceiling (T : Frame Z.series P b) (I : Sector)
    {t : α → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Ceil D) :
    (U.separate T I t).Ceil D := by
  refine ceil_finset_sup hd fun i _ => ?_
  refine Ceil.pull (Ceil.pull ?_ hd T.lit) hd _
  refine ceil_finset_sup hd fun a ha => ?_
  exact ceil_finset_sup hd fun j _ => T.ceil_jet I _ _ (hf a ha)

end Channels
#print axioms Channels.high
#print axioms Channels.ceiling
end ErdosWoods.Comparison.Orders.Jet
