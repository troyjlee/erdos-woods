import OrdersScalarSupply
import SpectralPole

/-! # The common prefix gains the mass of the whole board -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)

open Cone ProbeCalculus WindowPrice Jet.Scalar
variable {Q : Prism v.resPrime E} {b : Budget v.resPrime} {κ t : ℝ}
  {Z : ScaledModel v κ}
  {X : Type} [Finite X] [Nonempty X] {M : Env X}
  {W : World Z.series} {I : Sector} {x : X → 𝓞 E} {S : Test E M}
  {T : Frame Z.series Q b}


variable {v A Y f}

theorem scalar_frame (hk : 0 < κ) (Z : ScaledModel v κ) (ha : Available v Q)
    (ht : 0 ≤ t) (Y : Division (base v.resPrime) C) (f : Weight A E) {c : ℝ} (hc : 0 < c) :
    ∃ b : Budget v.resPrime, ∃ T : Frame Z.series Q b, Ready T ∧
      ∀ D ∈ Y.parts, (Strip.rect b (D.scale c hc) t).Flat (D.scale c hc) t ∧
        (∀ i ∈ enumerate v A f (sample D), i.1 ≤ b.shifts) ∧
        2*(enumerate v A f (sample D)).length ≤ b.n := by
  obtain ⟨b,T,hr,he,hs,hn⟩ := available ha Z hk
    (∑ D ∈ Y.parts, (D.scale c hc).hi * t) A.last
    (Y.parts.sup (fun D => 2*(enumerate v A f (sample D)).length))
  refine ⟨b,T,hr,fun D hD => ⟨Strip.rect_flat ht ?_,fun i hi =>
    (enumerate_index v A f _ hi).le.trans hs, (le_sup (f:=fun D =>
      2*(enumerate v A f (sample D)).length) hD).trans hn⟩⟩
  exact (single_le_sum (f:=fun D => (D.scale c hc).hi * t)
    (fun _ _ => mul_nonneg (Band.hi_pos _).le ht) hD).trans he

theorem fee_order (Q : Prism v.resPrime E) (q : ℕ) (i : Jets.Slot v.resPrime E) :
    Q.w i (Q.of (q:𝓞 E)) = -log (v.abv (q:E)) / (v.resPrime.val:ℝ)^i.1 := by
  obtain ⟨m,g,rfl⟩ := location_surj v i
  rw [Prism.w,Q.ev_of,location_emb]
  change -log ‖emb v g⁻¹ ((q:𝓞 E):E)‖ / _ = _
  rw [emb_norm]
  simp


theorem prefix_loss (T : Frame Z.series Q b) (I : Sector)
    (sub : A.panelCuts v.resPrime ⊆ C) (q : ℕ) [NeZero q]
    (h : Fits Y (enumerate v A f) b t)
    (hu : ReadyAt Y (enumerate v A f) Q t (-log (v.abv (q:E)))) :
    let R := actual T I Y (enumerate v A f) t
    R.cap - (R.pull (scaleBy (q:𝓞 E) v.resPrime b)).cap =
      -log (v.abv (q:E)) * boardMass A f := by
  have h₀ : ReadyAt Y (enumerate v A f) Q t 0 := by
    intro D hd
    rw [fee_zero,add_zero]
    refine (le_add_of_nonneg_right ?_).trans (hu D hd)
    unfold Jet.Scalar.fee
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [← fee_order Q]
    exact Q.w_nonneg ..
  dsimp only
  rw [actual_price T I h h₀, actual_paid T I h hu _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
      (fee_order Q q), ← sum_sub_distrib,← price_fee v A Y f sub]
  exact sum_congr rfl fun D _ => by ring

theorem prefix_floor (ha : Available v Q) (sub : A.panelCuts v.resPrime ⊆ C)
    (hk : 0 < κ) (ht : 0 ≤ t) (Z : ScaledModel v κ)
    (q : ℕ) [NeZero q] (hu : ReadyAt Y (enumerate v A f) Q t (-log (v.abv (q:E))))
    (hx : M.Typed I x)
    (hS : ∀ g J, x ∈ deliveries S I κ g⁻¹ (Band.scale (J:A.Piece).val κ hk) (f g J) t) :
    (Read.tap (up t) (fun _ z => modO q (x z))).UB (S.read Z)
      (Asymptotic.const Z.U (I.mass * (t * Real.log (Nat.card (ModO E q)) -
        (-log (v.abv (q:E))) * boardMass A f))) := by
  obtain ⟨b,T,hr,h⟩ := scalar_frame hk Z ha ht Y f zero_lt_one
  have hf : Fits Y (enumerate v A f) b t := by simpa [Fits] using h
  have hc : (actual T I Y (enumerate v A f) t).Ceil t := by
    refine BProbe.Ceil.pull ?_ ht _
    refine BProbe.ceil_finset_sup ht fun D hD =>
      BProbe.ceil_finset_sup ht fun _ _ => T.ceil_jet I _ _ (hf D hD).1.ceil
  have hp := prefix_price I hx ht hc q
  rw [← prefix_loss T I sub q hf hu]
  exact hp.mono le_rfl (contains_jet hk sub hf hr hx hS)

#print axioms prefix_floor
end ErdosWoods.Comparison.Orders.Radicals
