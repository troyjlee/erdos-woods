import SpectralPreparation
import OrdersRebate

/-!
# From the local histories to the measured overlap

The high test can carry an arbitrary common arithmetic prefix.
Its overlap pays for the sampled net value together with the
mean trace and the different term. The same frame works for
every input sector.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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
  (T : Frame Z.series D.Q b) [NeZero q] [NeZero N]

theorem gain (hA : A.Narrow) (hd : 0 ≤ d) (hu : L.Upper q H) (hb : L.Fits b (d+H))
    (hN : v.resPrime.val ^ b.n ∣ N) (I : Sector) :
    Y.estimate (r.panelValue v A D t n) ≤
      (Jet.portal q hN (pow_dvd_pow v.resPrime.val hb.small) (r.observe A n)
        (rho n (r.integralFrame v).direct) (taps (Row.ratio y j) v.resPrime w) H L.d
        ((r.channels v A D t n Y).separate T I (fun _ => H))).cap -
      H * Real.log (Nat.card (Jet.Operands E (Channel A E n) (Rows n) q)) := by
  let i := location v 0 1
  let z := diagAt v (q:=Row.ratio y j) D.Q
  have hH : H ≤ d+H := le_add_of_nonneg_left hd
  have hv (B : Band) (k : Fin 2) : z B k ≠ 0 :=
    (sampleShift (Row.ratio y j) v.resPrime B).nonzero D.Q i k
  have h0 (B : Band) : 0 ≤ B.lo * L.d :=
    mul_nonneg B.pos.le L.nonneg
  have ha := r.assigned v A D t n Y
  have U := (r.channels v A D t n Y).above_prefix T I n (r.integralFrame v).direct
    (D.Q.of.mapMatrix (r.integralFrame v).inverse)
    (r.frame_left v D.Q) (r.frame_right v D.Q) i z
    (fun _ _ => bracket_teich _ _) (fun B _ => hv B)
    (taps (Row.ratio y j) v.resPrime w) (taps_pos _ _ L.weight)
    (fun B hB => tap_bound v D.Q i (L.ratio B hB)) L.x L.history (fun _ => L.d)
    (fun B hB => hb.flat B hB _ L.nonneg (hu.1.trans hH))
    L.cost hb.room.shifts hb.room.precision (ha.covers hb.room)
    (fun B _ a => le_trans (r.channel_contacts v A D t n Y hA B a).le (h0 B))
    (r.observe A n) ha (r.channel_area v A D t n Y)
    L.nonneg (fun k => (L.depth k).trans hu.1) hu.1 (fun _ _ => le_rfl)
    (fun B hB => hb.flat B hB _ (L.nonneg.trans hu.1) hH)
    L.reads hb.small q hu.2 hN
  refine le_trans ?_ U
  refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_ B.width_pos.le
  rw [r.channel_fee v A D t n Y hA B,sub_zero]
  exact L.bound B hB

#print axioms gain
end LowTest
end ErdosWoods.Comparison.Orders.Radicals
