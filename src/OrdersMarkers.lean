import OrdersGate
import OAI.NumberTheory.Beal.WindowPrice.Local
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Cone

set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-!
# Reading independent marker leaves in actual price tests

A leaf is one ordinary, undenominated window. At a multiplication gate
a tap on the difference from the intended integral output transfers
the resulting jet back into the middle sector, so it can be reused as
an input. Both ingredients are ordinary `WindowPrice.Test` values.
-/

variable {I : Sector} {x y z : X → 𝓞 K} {a : Angle}
variable {s : Jets.Slot v.resPrime K} {f g h : Strip b} {j k : ℕ}
variable {S R : Test K A}

def leaf (τ : Gal(K/ℚ)) (hx : A.Typed I x) (D : Band) (t : ℝ) : Test K A :=
  Test.win (Win.marker I ((fun r => τ⁻¹ • r) ∘ x) (hx.post _)) D t

def bind (hx : A.Typed a.left x) (hy : A.Typed a.right y) (hz : A.Typed a.mid z)
    (t : ℝ) : Test K A :=
  Test.tap ⟨output a, fun u => z u - x u * y u, by
    intro r r' hr
    dsimp only
    rw [hz.mono a.mid_le hr, hx.mono a.left_le hr, hy.mono a.right_le hr], 0⟩ t

/-- A test supplies a jet at a given slot and sector. -/
def Sends (T : Frame Z.series P b) (S : Test K A) (I : Sector) (s : Jets.Slot v.resPrime K)
    (j : ℕ) (g : Strip b) (x : X → 𝓞 K) : Prop :=
  ∀ (W : World Z.series) (u : W.Val (fun _ => X)), W.Sees (S.read Z) u →
    W.Has (T.jet I s j g).raw (T.push W (fun i w => x (u i w)))

theorem leaf_sends (r : Ready T) (τ : Gal(K/ℚ)) (hx : A.Typed I x) (D : Band) (t : ℝ)
    (m : ℕ) (hm : m ≤ b.shifts)
    (bound : ∀ z, 0 < z → g z ≤ D.up 0 t (freq v κ m * z)) :
    Sends T (leaf τ hx D t) I (m, emb v τ) 1 g x := by
  have := Cone.costs
  have := bose
  have := profiles
  intro W u hu
  rw [leaf, Test.read_win, Win.slope_one (w := Win.marker _ _ _) rfl,
    Win.sees_read, Band.lid_zero] at hu
  have hw : Z.RealizesProfile W (.full I) (D.up 0 t)
      (τ⁻¹ • (fun i w => x (u i w) : W.Val (fun _ => 𝓞 K))) := hu.2
  exact World.supplies_full.mp (r.of_realizesProfile hm hw (D.window_up _ _) bound)

theorem Sends.add (hx : Sends T S I s j g x) (hy : Sends T R I s j g y) :
    Sends T (S+R) I s j g (x+y) := by
  intro W u hu
  rw [Test.read_add, World.sees_sup] at hu
  change W.Has _ (T.push W ((fun i w => x (u i w)) + (fun i w => y (u i w))))
  rw [map_add]
  exact (hx _ _ hu.1).add (hy _ _ hu.2)

theorem Sends.scale (hx : Sends T S I s j g x) (d : 𝓞 K) :
    Sends T S I s j g (d • x) := by
  intro W u hu
  let e : W.Val (fun _ => 𝓞 K) := fun i w => x (u i w)
  have ha : W.Supplies (.full I) (T.jet I s j g) (T.push W e) :=
    World.supplies_full.mpr (hx _ _ hu)
  have hh := Frame.supply_smul (T := T) (c := .full I) (x := e) (W := W)
    (A := T.jet I s j g) (T.stable_jet I s j g) ha d
  exact World.supplies_full.mp hh

theorem restore {c : Cut} {B : BProbe Z.series c.J T.X} {t : ℝ}
    {U U' : W.Val (fun _ => 𝓞 K)} (upper : B.Ceil t)
    (h₀ : W.Supplies c B (T.push W U)) (ht : W.Typed c.J U')
    (hd : W.HasTapMod c t 0 (U' - U)) : W.Has B.raw (T.push W U') := by
  have h' := h₀.add (Frame.supply_exact upper hd)
  rw [map_sub, add_sub_cancel] at h'
  rw [← Probe.res_focus B.raw 0 c.le, World.has_res c.le]
  exact ⟨ht.map (fun i => T.global i),h'⟩

theorem Sends.product (hs : s.1 ≤ b.shifts) (sum : 2*(j+k) ≤ b.n)
    (hf : Strip.Gate a f ⊥ h) (hg : Strip.Gate a ⊥ g h)
    (tx : A.Typed a.left x) (ty : A.Typed a.right y) (tz : A.Typed a.mid z)
    (hx : Sends T S a.left s j f x) (hy : Sends T R a.right s k g y)
    {t : ℝ} (ceil : h.Ceil t) :
    Sends T (S + R + bind tx ty tz t) a.mid s (j+k) h z := by
  intro W u hu
  simp only [Test.read_add, World.sees_sup] at hu
  have hp := gate T hs sum hf hg (hx _ _ hu.1.1) (hy _ _ hu.1.2)
  rw [← map_mul] at hp
  have ht := hu.2
  rw [bind, Test.read_tap, Tap.read] at ht
  have hb := (World.sees_tapMod (c := output a)
    (f := fun u => z u - x u * y u)
    (A := A) (by intro u u' he; dsimp only; rw [tz.mono a.mid_le he, tx.mono a.left_le he,
      ty.mono a.right_le he])).mp ht
  exact restore (T := T) (W := W) (c := output a) (B := T.jet a.mid s (j+k) h) (t := t)
    (U := (fun i w => x (u i w)) * (fun i w => y (u i w)))
    (U' := fun i w => z (u i w)) (T.ceil_jet a.mid s (j+k) ceil) hp
    (hb.1.typed (f := fun _ => z) (Filter.Eventually.of_forall (fun _ => tz))) hb.2

#print axioms leaf_sends
#print axioms Sends.product
end ErdosWoods.Comparison.Orders.Jet
