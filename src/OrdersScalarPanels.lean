import OrdersScalarJoint
import SelectedSample

/-! # Independent scalar packets on an arbitrary local division -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
open Finset Filter OAI.NumberTheory.Transcendence.Arith

namespace Scalar
open Haar
variable {cuts : Finset ℝ} (Y : Division (base p) cuts) (U : ℝ → List (Jets.Slot p K))

def probe (t : ℝ) := Y.parts.sup (fun D => joint T I (U (sample D)) (Strip.rect b D t))

def actual (t : ℝ) := (probe T I Y U t).pull T.lit

def ReadyAt (P : Prism p K) (t : ℝ) (w : ℝ) : Prop :=
  ∀ D ∈ Y.parts, interaction P (U (sample D)) + fee p (U (sample D)) w ≤ D.lo * t

def Fits (b : Budget p) (t : ℝ) : Prop :=
  ∀ D ∈ Y.parts, (Strip.rect b D t).Flat D t ∧
    (∀ i ∈ U (sample D), i.1 ≤ b.shifts) ∧ 2*(U (sample D)).length ≤ b.n

variable {Y U} {t w : ℝ}


omit [NumberField K] in
theorem aliasing (h : Fits Y U b t) :
    (Y.parts.sup fun D => Strip.rect b D t).Simple :=
  ⟨base p,period p,on_sup fun D hD => (h D hD).1.onBand.mono (Y.under D hD)⟩

theorem lower :
    probe T I Y U t ≤ T.F I (Y.parts.sup fun D => Strip.rect b D t) :=
  Finset.sup_le fun _ ha => (joint_le T I _ _).trans (T.F_mono I (Finset.le_sup (f:=fun D => Strip.rect b D t) ha))

def scaleBy (a : 𝓞 K) (p : Nat.Primes) (b : Budget p) (_ : ι) : ModO K (p.val^b.n) →+ ModO K (p.val^b.n) :=
  AddMonoidHom.mulLeft (modO _ a)

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Q : Prism v.resPrime E} {b₁ : Budget v.resPrime}
    (T₁ : Frame Z.series Q b₁) (I₁ : Sector)
    {U₁ : ℝ → List (Jets.Slot v.resPrime E)}
    {Y₁ : Division (base v.resPrime) cuts}
theorem actual_price (h : Fits Y₁ U₁ b₁ t) (hu : ReadyAt Y₁ U₁ Q t 0) :
    (actual T₁ I₁ Y₁ U₁ t).cap =
      ∑ D ∈ Y₁.parts, ((U₁ (sample D)).length * (D.len*t) - D.width * interaction Q (U₁ (sample D))) := by
  rw [actual,T₁.cap_lit (aliasing h) (lower T₁ I₁),probe]
  rw [Channels.scalar_sum T₁ I₁ (w:=fun D => Strip.rect b₁ D t)
    (fun _ _ => joint_le T₁ I₁ _ _) (fun D hd E he hn =>
      (h D hd).1.onBand.disjoint (h E he).1.onBand (Y₁.apart D hd E he hn))]
  refine sum_congr rfl fun D hD => ?_
  rw [capacity T₁ I₁ (h D hD).2.1 (h D hD).2.2 (high_rect (h D hD).1
    (by simpa using hu D hD)),(h D hD).1.area]

theorem actual_paid (h : Fits Y₁ U₁ b₁ t) (hu : ReadyAt Y₁ U₁ Q t w)
    (a : 𝓞 E) (hn : a ≠ 0) (hc : ∀ i, Q.w i (Q.of a) = w / (v.resPrime.val:ℝ)^i.1) :
    ((actual T₁ I₁ Y₁ U₁ t).pull (scaleBy a v.resPrime b₁)).cap =
      ∑ D ∈ Y₁.parts, ((U₁ (sample D)).length * (D.len*t) -
        D.width * (interaction Q (U₁ (sample D)) + fee v.resPrime (U₁ (sample D)) w)) := by
  have hm : (actual T₁ I₁ Y₁ U₁ t).pull (scaleBy a v.resPrime b₁) =
      (T₁.C.star (Q.of a) (probe T₁ I₁ Y₁ U₁ t)).pull T₁.lit := by
    rw [actual,Coeff.star,pull_pull,pull_pull]
    refine pull_congr _ ?_
    filter_upwards [T₁.compatible a] with i hi x
    change T₁.literal i (modO _ a * x) = T₁.C.rep (Q.of a) i * T₁.literal i x
    rw [map_mul,hi]
  have hl := (T₁.C.star_mono (Q.of a) (lower T₁ I₁ (Y:=Y₁) (U:=U₁) (t:=t))).trans
    (T₁.C.star_le (T₁.stable_F I₁ _) _)
  rw [hm,T₁.cap_lit (aliasing h) hl,probe,Coeff.star_finset_sup]
  rw [Channels.scalar_sum T₁ I₁ (w:=fun D => Strip.rect b₁ D t)
    (fun _ _ => (T₁.C.star_mono _ (joint_le T₁ I₁ _ _)).trans (T₁.C.star_le (T₁.stable_F I₁ _) _))
    (fun D hd E he hn => (h D hd).1.onBand.disjoint (h E he).1.onBand (Y₁.apart D hd E he hn))]
  refine sum_congr rfl fun D hD => ?_
  rw [paid T₁ I₁ (h D hD).2.1 (h D hD).2.2 w _ hc (nonzero Q hn)
    (high_rect (h D hD).1 (hu D hD)),(h D hD).1.area]

#print axioms actual_paid
end Scalar
end ErdosWoods.Comparison.Orders.Jet
