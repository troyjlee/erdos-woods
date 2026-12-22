import OrdersB4
import OrdersPriceSplice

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
variable {Y : Type} [Finite Y] [AddCommGroup Y] {c : Cut}

/-- Read the local component above a common baseline. The ambient input
sector can be larger than the sector on which the price is assessed. -/
def assess (A : Env X) (c : Cut) (d : ℝ) (f : X → Y)
    (P : BProbe Z.series c.J (fun _ => Y)) :
    Discount.Local Z A :=
  ((P.raw.shift (up d)).focus c.I 0).read (fun _ => f)

theorem sees_assess {f : X → Y} (hf : A.Typed c.I f) {d : ℝ}
    {P : BProbe Z.series c.J (fun _ => Y)} {x : W.Val (fun _ => X)} :
    W.Sees (assess A c d f P) x ↔
    W.Assigns (fun _ => A) x ∧
    W.Has ((P.raw.shift (up d)).focus c.I 0) (fun i ω => f (x i ω)) :=
  World.sees_read (.of_forall fun _ => hf)

/-- The common baseline drops out of the price of a refinement. -/
theorem assess_gain {f : X → Y} (hf : A.Typed c.I f) (d : ℝ)
    {P Q : BProbe Z.series c.J (fun _ => Y)} (h : Q ≤ P) :
    Afford (assess A c d f P) (assess A c d f Q) (c.J.mass * (P.cap - Q.cap)) := by
  unfold Afford assess
  have hu : Q.raw.shift (up d) ≤ P.raw.shift (up d) := Probe.shift_le_shift_iff.mpr h
  refine (Probe.read_ub (.of_forall fun _ => hf) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ c.le, Probe.defect_of_ge hu, Probe.len_shift,
    Probe.len_shift, add_sub_add_right_eq_sub, BProbe.len_raw, BProbe.len_raw, ← map_sub,
    ← mul_sub]


open Filter
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]

theorem hear_mono {I : Sector} (e : m ∣ M) (h : M ∣ N) {D H : ℝ} (hD : 0 ≤ D) (hd : D ≤ H) :
    hear (L:=Z.series) I K γ r (e.trans h) D ≤ hear I K γ r h H := by
  let G := hear (L:=Z.series) I K γ r e D
  have eq : G.pull (shrink h) = hear I K γ r (e.trans h) D := by
    refine eq_of_cap_le (hear_lower h e le_rfl) ?_
    dsimp only [G]
    rw [cap_pull _ _ (shrink_surj h), hear_price _ hD, hear_price _ hD]
  rw [← eq]
  exact pull_mono _ ((le_tap (hD.trans hd)).mpr (((ceil_tap hD).pull hD _).mono hd))

theorem portal_le {H D : ℝ} (hD : 0 ≤ D) (hd : D ≤ H) (h : M ∣ N) (e : m ∣ M)
    (E : γ → r → 𝓞 K) (F : Matrix r r (𝓞 K)) (d : r → ℝ)
    {I : Sector} (B : BProbe Z.series I (fun _ => γ → ModO K M)) :
    portal q h e E F d H D B ≤
      hear I K γ r (Nat.mul_dvd_mul_left q (e.trans h)) H := by
  apply inf_le_right.trans
  apply sup_le
  · exact hear_mono (dvd_mul_right q m) _ (hD.trans hd) le_rfl
  · exact pull_mono _ ((le_tap (hD.trans hd)).mpr ((ceil_tap hD).mono hd))

theorem prefix_improvement {h : m ∣ N} (h₁ : q ∣ m)
    {f : X → Operands K γ r N} (hf : A.Typed c.I f) (d : ℝ)
    {Q : BProbe Z.series c.J (fun _ => Operands K γ r N)}
    {H : ℝ} (hh : 0 ≤ H)
    (hQ : Q ≤ hear c.J K γ r h H)
    {x : ℝ} (hx : x ≤ Q.cap - H * Real.log (Nat.card (Operands K γ r q))) :
    Afford (assess A c d f (hear c.J K γ r h H)) (assess A c d f Q)
      (c.J.mass * (H * Real.log (Nat.card (Operands K γ r (m/q))) - x)) := by
  obtain ⟨r',hr⟩ := h₁
  have qp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : 0 < r' := Nat.pos_of_mul_pos_left (hr ▸ Nat.pos_of_ne_zero (NeZero.ne m))
  let : NeZero r' := ⟨hp.ne'⟩
  have hc : Nat.card (Operands K γ r m) =
        Nat.card (Operands K γ r q) * Nat.card (Operands K γ r r') := by
      simp only [Operands,Nat.card_prod,Nat.card_fun,ModO.card,hr,mul_pow]
      ring
  refine (assess_gain hf d hQ).weaken (mul_le_mul_of_nonneg_left ?_ c.J.mass_pos.le)
  rw [hear_price _ hh,hc, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    show m/q = r' by rw [hr,Nat.mul_div_cancel_left _ qp]]
  linarith only [hx]

#print axioms prefix_improvement
#print axioms assess_gain
#print axioms portal_le
end ErdosWoods.Comparison.Orders.Jet
