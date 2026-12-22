import OrdersScalarMass

/-! # Nominal contact discount on arbitrary leaves -/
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

variable {c : ℝ}
def leafProbe (T : Frame Z.series Q b) (I : Sector) (Y : Division (base v.resPrime) C)
    (f : Weight A E) (hc : 0 < c) (t : ℝ) :=
  (Y.parts.sup fun D => joint T I (enumerate v A f (sample D))
    (Strip.rect b (D.scale c hc) t)).pull T.lit

def Enough (b : Budget v.resPrime) (hc : 0 < c) (t : ℝ) : Prop :=
  ∀ D ∈ Y.parts, (Strip.rect b (D.scale c hc) t).Flat (D.scale c hc) t ∧
    (∀ i ∈ enumerate v A f (sample D), i.1 ≤ b.shifts) ∧
    2*(enumerate v A f (sample D)).length ≤ b.n

variable {v A Y f}


theorem leaf_cost (hc : 0 < c) (T : Frame Z.series Q b) (I : Sector)
    (sub : A.panelCuts v.resPrime ⊆ C) (h : Enough v A Y f b hc t)
    (hu : ReadyAt Y (enumerate v A f) Q (c*t) 0) :
    (leafProbe v A T I Y f hc t).cap =
      boardLength A f * t - Y.estimate (fun u => interaction Q (enumerate v A f u))/c := by
  let g (D : Band) := Strip.rect b (D.scale c hc) t
  have hp : (Y.parts.sup g).Simple := by
    refine ⟨(Haar.base v.resPrime).scale c hc,?_,Jet.on_sup fun D hd =>
      (h D hd).1.onBand.mono ?_⟩
    · change c*(v.resPrime.val:ℝ) = _ * (c*1);ring
    · intro u hu
      exact (Band.mem_scale ..).mpr (Y.under _ hd ((Band.mem_scale ..).mp hu))
  have hsep : ∀ D ∈ Y.parts, ∀ B ∈ Y.parts, D ≠ B → Disjoint (g D) (g B) := by
    intro D hd B hb ne
    refine (h D hd).1.onBand.disjoint (h B hb).1.onBand (Set.disjoint_left.mpr ?_)
    exact fun _ h₁ h₂ => Set.disjoint_left.mp (Y.apart D hd B hb ne)
      ((Band.mem_scale ..).mp h₁) ((Band.mem_scale ..).mp h₂)

  have hle : (Y.parts.sup fun D => joint T I (enumerate v A f (sample D)) (g D)) ≤
      T.F I (Y.parts.sup g) :=
    Finset.sup_le fun D hd => (joint_le T I _ _).trans (T.F_mono I (Finset.le_sup hd))
  rw [leafProbe,T.cap_lit hp hle,Jet.Channels.scalar_sum T I
    (w:=g) (fun _ _ => joint_le T I _ _) hsep,
    ← price_length v A Y f sub,Division.estimate,sum_mul,sum_div,←sum_sub_distrib]
  refine sum_congr rfl fun D hd => ?_
  have h₁ := hu D hd
  rw [fee_zero,add_zero,←mul_assoc, mul_comm D.lo] at h₁
  rw [capacity T I (h D hd).2.1 (h D hd).2.2
    (Jet.high_rect (h D hd).1 (by rwa [Band.lo_scale])),
    (h D hd).1.area, Band.len_scale, Band.width_scale]
  ring

#print axioms leaf_cost
end ErdosWoods.Comparison.Orders.Radicals
