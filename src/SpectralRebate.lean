import SpectralGain

/-!
# The local archive price for an actual marked row

The auxiliary modulus needed by the arithmetic frame may be
enlarged after forming the test. Only the lower precision enters
the constraint on the modulus of the archive.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


open Cone ProbeCalculus WindowPrice Filter
open ErdosWoods.Comparison.Orders.Symmetric (J History depthShift interaction)
open Haar (sample sampleShift)
variable {κ : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}
  {w : ℝ} {d H : ℝ} {q N : ℕ}

namespace LowTest
variable {r v A D t n Y} (L : LowTest r v A D t n Y w)
  (T : Frame Z.series D.Q b) [NeZero q]

open SpectralBound
variable {X : Type} [Finite X] [Nonempty X] {U : Env X}
  {B : Exchange U} {S V : Test E U} {c : Cut} {M : ℕ} [NeZero M]

theorem rebate (hA : A.Narrow) (sub : A.panelCuts v.resPrime ⊆ C)
    (hd : 0 ≤ d) (hu : L.Upper q H) (hb : L.Fits b (d+H)) (hk : 0 < κ)
    (he : v.resPrime.val ^ L.ℓ ∣ M)
    {f g : X → Jet.Inputs E (Channel A E n) (Rows n)} (hf : U.Typed c.I f) (hg : U.Typed c.I g)
    (hs : ∀ (W : World Z.series) (z : W.Val (fun _ => X × X)), B.Mixed Z S V W z →
      Jet.Joint T W c d H q (r.observe A n) (fun a => a.1⁻¹) (fun a => a.2.1.val)
        (r.depthAt A t n) hk L.d (rho n (r.integralFrame v).direct)
        (taps (Row.ratio y j) v.resPrime w)
        (fun i ω => f (z i ω).1) (fun i ω => g (z i ω).2)) :
    Jet.Rebate B S V Z (Jet.extra hg (q*M) (d+H))
      (c.J.mass * H * Real.log (Nat.card (Jet.Operands E (Channel A E n) (Rows n) M)))
      (c.J.mass * Y.estimate (r.panelValue v A D t n)) := by
  have hN := dvd_mul_right (v.resPrime.val ^ b.n) M
  exact (r.channels v A D t n Y).rebate T hf hg hk hd L.nonneg hu.1
    (taps_pos _ _ L.weight) ((r.assigned v A D t n Y).covers hb.room)
    (r.channel_matches v A D t n Y sub)
    (fun B hB => hb.flat B hB _ (add_nonneg hd (L.nonneg.trans hu.1)) le_rfl)
    hN (pow_dvd_pow _ hb.small) he (dvd_mul_left _ _) hs
    (L.gain T hA hd hu hb hN c.J)

#print axioms rebate
end LowTest
end ErdosWoods.Comparison.Orders.Radicals
