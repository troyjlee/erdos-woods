import OrdersAssess
import OAI.NumberTheory.Beal.JetBounds.Extraction
import OAI.NumberTheory.Beal.SpectralBound.Local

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
open SpectralBound
open FlagOverlap (Gets gets_bot gets_sup gets_pull gets_all)
variable {c : Cut} {d H : ℝ}
variable {r : Type} [Fintype r] [Fintype γ]
variable {q m M N : ℕ} [NeZero q] [NeZero m] [NeZero M] [NeZero N]

/-- Integral signals carried by the two summands of the reserve. -/
abbrev Inputs (K : Type) [Field K] (γ r : Type) :=
  (γ → 𝓞 K) × (r → 𝓞 K)

def samples (m : ℕ) : Inputs K γ r →+ Operands K γ r m :=
  (residue m).prodMap (residue m)

omit [NumberField K] [Fintype γ] [Fintype r] [NeZero m] [NeZero N] in
theorem shrink_samples (h : m ∣ N) {ι : Type} (i : ι) (x : Inputs K γ r) :
    shrink h i (samples N x) = samples m x :=
  Prod.ext (funext fun _ => down_modO h i _) (funext fun _ => down_modO h i _)

def accepts (W : World Z.series) (c : Cut) (d : ℝ) (m : ℕ)
    (x : W.Val (fun _ => Inputs K γ r)) : Prop :=
  Tapped W c d m (fun i ω => (x i ω).1) ∧
  Tapped W c d m (fun i ω => (x i ω).2)

variable {x : W.Val (fun _ => Inputs K γ r)}

theorem accepts_mask {t : ℝ} (ht : W.Typed c.I x) (ha : W.At 0 x) :
    accepts W c t m x ↔
      W.Has (Probe.mask c.J 0 (up t) : Probe Z.series c.I (fun _ => Operands K γ r m))
        (fun i ω => samples m (x i ω)) := by
  rw [accepts,tapped_iff (ht.map (fun _ => Prod.fst)) (ha.map (fun _ => Prod.fst)),
    tapped_iff (ht.map (fun _ => Prod.snd)) (ha.map (fun _ => Prod.snd))]
  constructor
  · rintro ⟨h,k⟩
    have a := h.mask_map c.le (fun _ => AddMonoidHom.inl _ (r → ModO K m))
    have b := k.mask_map c.le (fun _ => AddMonoidHom.inr (γ → ModO K m) _)
    have hab := a.add b
    simpa [Pi.add_def,AddMonoidHom.inl_apply,AddMonoidHom.inr_apply] using! hab
  · intro h
    exact ⟨h.mask_map c.le (fun _ => AddMonoidHom.fst ..),
      h.mask_map c.le (fun _ => AddMonoidHom.snd ..)⟩

theorem accepts_basal (ht : W.Typed c.I x) (ha : W.At 0 x) (hx : accepts W c d 0 x) :
    Gets W c d ⊥ (fun i ω => samples N (x i ω)) :=
  gets_bot.mpr ((accepts_mask ht ha).mp ⟨hx.1.dvd, hx.2.dvd⟩)

theorem accepts_hear (ht : W.Typed c.I x) (ha : W.At 0 x) (hd : 0 ≤ d) (hh : 0 ≤ H)
    (hx : accepts W c d 0 x) (h : m ∣ N) :
    Gets W c d (hear c.J K γ r h H) (fun i ω => samples N (x i ω)) ↔
      accepts W c (d+H) m x := by
  rw [hear,gets_pull hd (accepts_basal ht ha hx),Gets,raw_tap hh,
    Probe.shift_tap,add_comm,← up_add,accepts_mask ht ha]
  simp_rw [shrink_samples]
  rfl

#print axioms accepts_hear
end ErdosWoods.Comparison.Orders.Jet
