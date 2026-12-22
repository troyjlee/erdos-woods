import OrdersRefresh

/-!
# The three-way observations above a prefix

We read the joint packet, the difference and flag taps, and a fixed
number of extra digits. All three readings already include the prefix.
The gain above that prefix is bounded below by the capacity of the
ordinary low-resolution common probe.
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
open Filter
variable {M N q : ℕ} {r ι : Type} {u : Ultrafilter ι}
variable {L : Series u} {I : Sector}
variable [Fintype γ] [Fintype r] [NeZero q] [NeZero N]
variable [NeZero M] {m : ℕ} [NeZero m]

def portal (q : ℕ) [NeZero q] (h : M ∣ N) (e : m ∣ M)
    (E : γ → r → 𝓞 K) (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    (H D : ℝ) (B : BProbe L I (fun _ => γ → ModO K M)) :=
  let base := hear (L:=L) I K γ r (dvd_mul_right q N) H
  let mark := signal (h.trans (dvd_mul_left N q)) E B
  let flag := attend (L:=L) I γ (q*N) A d D
  let trunc := hear (L:=L) I K γ r (Nat.mul_dvd_mul_left q (e.trans h)) D
  ((base ⊔ mark) ⊓ (base ⊔ flag)) ⊓ (base ⊔ trunc)

theorem portal_gain (q : ℕ) [NeZero q] (h : M ∣ N) (e : m ∣ M)
    (E : γ → r → 𝓞 K) (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    {H D : ℝ} (hD : 0 ≤ D) (hu : D ≤ H)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, d j ≤ H)
    (B U : BProbe L I (fun _ => γ → ModO K M))
    (hb : B.Ceil H) (hc : U.Ceil D) (hm : U ≤ B.pull (times γ M (q : 𝓞 K)))
    (hk : U.pull (times γ M (m : 𝓞 K)) = ⊥) :
    (common U (listen I r M A d) (packet M E)).cap ≤
      (portal q h e E A d H D B).cap -
      H * Real.log (Nat.card (Operands K γ r q)) := by
  let G := listen (L:=L) I r M A d
  let C := common U G (packet M E)
  let Y := C.pull (shrink h)
  have hh := hD.trans hu
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have cy : Y ≤ (BProbe.tap H).pull (extend q N) := by
    rw [preserve_tap hh (extend_inj hq N)]
    exact (le_tap hh).mpr (((hc.mono hu).pull hh _).of_le inf_le_left |>.pull hh _)
  have cyM : Y ≤ (signal (h.trans (dvd_mul_left N q)) E B).pull (extend q N) := by
    rw [signal_extend,signal_lower]
    exact pull_mono _ (common_le_graph _ _ hm)
  have cyA : Y ≤ (attend (L:=L) I γ (q*N) A d D).pull (extend q N) := by
    rw [attend_extend A d hd hD]
    exact (pull_mono _ (common_le_links _ _ ((le_tap hD).mpr hc))).trans
      (attend_lower A d hd hD h)
  have cyT : Y ≤ (hear (L:=L) I K γ r
      (Nat.mul_dvd_mul_left q (e.trans h)) D).pull (extend q N) := by
    rw [further hD]
    obtain ⟨Q,hQ,hd',_⟩ := shorten G (packet M E) hD hc e hk
    refine hear_lower h e ?_
    rw [show C = _ from hQ.symm]
    exact pull_mono _ ((le_tap hD).mpr hd')
  have ycap : Y.cap = C.cap := cap_pull _ _ (shrink_surj h)
  have goal : Transport.restore (extend q N) (BProbe.tap H) Y ≤ portal q h e E A d H D B := by
    unfold portal
    dsimp only
    rw [base hh]
    refine le_inf (le_inf ?_ ?_) ?_
    · rw [sup_comm]
      exact restore_bound cyM ((le_tap hh).mpr ((hb.pull hh _).pull hh _))
    · rw [sup_comm]
      exact restore_bound cyA ((le_tap hh).mpr (attend_ceil hh hD hu hd he))
    · rw [sup_comm]
      exact restore_bound cyT ((le_tap hh).mpr (((ceil_tap hD).mono hu).pull hh _))
  have cap := cap_mono goal
  rw [restore_cap cy, ycap, ← base hh, hear_price _ hh, add_comm] at cap
  exact le_sub_iff_add_le.mpr cap

#print axioms portal_gain
end ErdosWoods.Comparison.Orders.Jet
