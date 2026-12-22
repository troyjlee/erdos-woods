import OrdersHigh

/-!
# A fixed bound on the number of digits

At each slot, a bound for one order can be multiplied by the slot
multiplicity. Taking the supremum suffices for the entire packet,
including the common part on the graph.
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

def Reads (t : α → ℝ) (ℓ : ℕ) : Prop :=
  ∀ a ∈ R.parts, ∀ i, ∀ j ∈ U.index a i, ∃ e : ℕ,
    (R.band a).hi * t a ≤ e * threshold v.resPrime (U.slot j).1 ∧
    e * U.depth a i j ≤ ℓ

theorem limited (T : Frame Z.series P b) (I : Sector)
    {t : α → ℝ} (hf : ∀ a ∈ R.parts, (Strip.rect b (R.band a) (t a)).Flat (R.band a) (t a))
    (hc : U.Covers b) {ℓ : ℕ} (he : U.Reads t ℓ) :
    (U.separate T I t).pull (times γ (v.resPrime.val^b.n) ((v.resPrime.val^ℓ : ℕ) : 𝓞 K)) =
      ⊥ := by
  unfold separate times
  rw [bundle_diag]
  refine le_bot_iff.mp (bundle_le_iff.mpr fun i => ?_)
  rw [← T.lit_star, map_natCast,marker,Coeff.star_finset_sup,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_le fun a ha => ?_
  rw [aligned,Coeff.star_finset_sup,pull_finset_sup,pull_finset_sup]
  refine Finset.sup_le fun j hj => ?_
  obtain ⟨e,hE,hle⟩ := he a ha i j hj
  obtain ⟨hs,hj'⟩ := hc a ha i j hj
  have hl := ((hf a ha).onBand.low (hf a ha).ceil).mono hE
  have hd : ((v.resPrime.val^(e*U.depth a i j) : ℕ) : P.R) ∣
      ((v.resPrime.val^ℓ : ℕ) : P.R) := by
    rw [Nat.cast_pow,Nat.cast_pow]
    exact pow_dvd_pow _ hle
  rw [T.C.kill_dvd (killed T I hs hj' hl) hd, pull_bot, pull_bot]

end Channels
#print axioms Channels.limited
end ErdosWoods.Comparison.Orders.Jet
