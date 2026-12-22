import OrdersPlayback
import OAI.NumberTheory.Beal.ProbeCalculus.Shift

/-!
# Uniform shift of the complete field tree

A uniform leaf tap supplies every shadow at the same temperature.
The shifted mask therefore has the same effect as a higher ceiling
with the original floor.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

variable {W : World L} {H c d b α β γ : ℝ}
namespace Batch
variable {P : Batch L I n F}

namespace Walk

theorem shift_mask {G : Type} [Finite G] [AddCommGroup G]
    {x : Signal W G} (ha : W.At 0 x) (hb : W.At (up c) x) :
    W.Has (Probe.mask (I:=a.all) a.mid 0 (up (H+c))) x ↔
      (W.shift (-up c)).Has (Probe.mask (I:=a.all) a.mid 0 (up H)) x := by
  have he : up (H+c) + -up c = up H := by rw [up_add,add_neg_cancel_right]
  constructor
  · intro h
    have h' := World.has_shift (a:=-up c) |>.mpr h
    rw [Probe.shift_mask _ _ _ a.mid_le,he] at h'
    exact h'.change_focus a.mid_le (World.shift_at.mpr (by simpa using hb))
  · intro h
    apply (World.has_shift (a:=-up c)).mp
    rw [Probe.shift_mask _ _ _ a.mid_le,he,zero_add]
    exact h.change_focus a.mid_le (World.shift_at.mpr (by simpa using ha))

theorem at_output {G : Type} [Finite G] [AddCommGroup G] {x y : Signal W G}
    (hh : 0 ≤ H) (hc : 0 ≤ c) (ht : W.Typed a.all x) (hy : W.Typed a.mid y)
    (hm : W.Has (Probe.mask (I:=a.all) a.mid 0 (up (H+c))) (x-y))
    (hx : W.At (up c) x) : W.At (up c) y := by
  have hp : (Probe.tap (up c) : Probe L a.mid (fun _ => G)) ≤ Probe.tap (up (H+c)) :=
    Probe.tap_mono fun _ _ => by simp; linarith
  apply (World.has_tap.mp ((World.has_focus_iff a.mid_le hp hy hm).mp ?_)).2
  exact (World.has_tap.mpr ⟨ht,hx⟩).mono
    (Probe.mask_le_tap a.mid_le (fun _ _ => by simpa using hc))

theorem tuned (u : Walk H P) : u.tune 0 0 0 = P.floor := by
  induction u with
  | leaf =>
    apply Read.ext
    intro W w hw
    erw [leaf_sees hw]
    simp only [zero_mul,sub_zero,up_zero]
    exact iff_of_true (World.at_pi.mp hw.zero) (World.sees_bot.mpr hw)
  | fork l r il ir =>
    rw [tune, mul_zero, il, ir,add_zero]
    rfl

theorem raised_seen (u : Walk H P) (hh : 0 ≤ H) (hc : 0 ≤ c)
    {w : Signal W P.X} (hw : W.Assigns (fun _ => P.env) w) :
    W.Sees (u.tune c c 0) w ↔ (W.shift (-up c)).Sees (u.tune 0 0 0) w := by
  induction u with
  | leaf =>
    rw [tuned]
    erw [leaf_sees hw,World.sees_bot]
    simp only [zero_mul,sub_zero,World.assigns_shift_iff hw,neg_neg]
    exact World.at_pi.symm
  | @fork a m P Q l r il ir =>
    obtain ⟨hx,hy⟩ := World.assigns_prod.mp hw
    obtain ⟨h₁,h₂⟩ := World.assigns_prod.mp hx
    have t := hx.typed (Eventually.of_forall fun _ => (arms P Q).typed_polynomial)
    have ty := (World.assigns_atom.mp hy).1
    have e := hx.zero.map (fun _ => (arms P Q).polynomial)
    rw [pair_sees l r hw,mul_zero,il h₁,ir h₂]
    constructor
    · rintro ⟨hl,hr,h⟩
      have hxs := (World.assigns_prod (W:=W.shift (-up c)) (A:=fun _ => P.env)
        (B:=fun _ => Q.env) (z:=fun i y => (w i y).1)).mpr ⟨hl.assigns,hr.assigns⟩
      have ht := (World.assigns_shift_iff hx).mp hxs
      rw [neg_neg] at ht
      have h₀ := ht.map (fun _ => (arms P Q).polynomial)
      have h₃ := at_output hh hc t ty h h₀
      have hys := (World.assigns_shift_iff (a:=-up c) hy).mpr (by simpa using h₃)
      rw [pair_sees l r (World.assigns_prod.mpr ⟨hxs,hys⟩),mul_zero,add_zero]
      exact ⟨hl,hr,(shift_mask (e.sub hy.zero) (h₀.sub h₃)).mp h⟩
    · intro h
      have ht := (World.assigns_shift_iff hw).mp h.assigns
      rw [neg_neg] at ht
      rw [pair_sees l r h.assigns,mul_zero,add_zero] at h
      exact ⟨h.1,h.2.1,(shift_mask (e.sub hy.zero) (ht.map fun _ x =>
        (arms P Q).polynomial x.1-x.2)).mpr h.2.2⟩

theorem raised (u : Walk H P) (hh : 0 ≤ H) (hc : 0 ≤ c) :
    u.tune c c 0 = P.floor.raise c := by
  apply Read.ext
  intro W w hw
  rw [World.sees_raise hc,u.raised_seen hh hc hw,u.tuned]

#print axioms raised
end Walk
end Batch
end ErdosWoods.Comparison.Orders.Tree
