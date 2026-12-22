import OrdersSweepSupply
import OrdersSweepCollect

/-!
# Deducting the full joint rebate from the noisy sweep
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField


open OAI.NumberTheory.Transcendence.Arith Filter
open Finset
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {b : Budget v.resPrime} {P : Prism v.resPrime K}
variable {T : Frame L.series P b} {I : Sector} {W : World L.series}
variable {m j : ℕ} {t h : ℝ}

variable {A C : Type} [Fintype A] [Fintype C]
namespace Bands
variable {B : Bands v.resPrime A} {V : C → Type}
variable [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]
variable {red : ∀ i, 𝓞 K →+ V i}
variable {R : Quote A Gal(K/ℚ) C j t h}
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}

attribute [local instance] tileFin
variable {z : Tile v.resPrime K j (∀ i, V i) → 𝓞 K}
namespace Supply
variable (hs : B.Supply T I red R U r)
include hs


theorem exposes (hr : E.Typed I r) (hl : see L.series E t r ≤ U)
    (hm : m.Coprime v.resPrime.val)
    (hi : ∀ i, Function.Injective (fun y : V i => m • y))
    (hz : ∀ x, modO _ (z x) = x.1)
    (hz' : ∀ x i, red i (z x) = x.2 i)
    (ht : 0 ≤ t)
    {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Tile v.resPrime K j (∀ i, V i))}
    (hx : W.Sees U x) (ha : W.Assigns (fun _ => Env.atom I _) y)
    (hy : W.At (up t) (fun d ω => z (y d ω)))
    (hn : W.At (up h) (fun d ω => noisy m r z (x d ω,y d ω))) :
    W.Sees (B.extra T I (emb v) V R z) y := by
  have ht' : W.At (up t) y := by
    refine hy.of_factors (Eventually.of_forall fun d ω ω' e => ?_)
    exact Prod.ext (by rw [← hz,← hz,e]) (funext fun i => by rw [← hz',← hz',e])
  let f : W.Val (fun _ => 𝓞 K) := fun d ω => r (x d ω)
  let g : W.Val (fun _ => 𝓞 K) := fun d ω => z (y d ω)
  have ht₁ : W.Typed I (f+(m:𝓞 K) • g) := (hx.assigns.typed (f:=fun _ => r)
    (.of_forall fun _ => hr)).add (ha.typed (f:=fun _ y => (m:𝓞 K) * z y)
      (.of_forall fun _ => Env.typed_atom))
  have ht₂ : W.At 0 (f+(m:𝓞 K) • g) :=
    (hx.assigns.zero.map (fun _ => r)).add (ha.zero.map (fun _ y => (m:𝓞 K)*z y))
  change W.At (up h) (f+(m:𝓞 K) • g) at hn
  refine B.collect T I (emb v) V R ht ha ht' (fun a l i => ?_) (fun i => ?_)
  · have hd : (B.rates R.main b t a l i).Ceil h := by
      have he := add_nonneg ht (R.main_range a l i).1
      exact ((Strip.le_rect he).mp (le_refl (B.rates R.main b t a l i))).2.mono
        (by linarith only [(R.main_range a l i).2])
    exact World.supplies_full.mp (cancel (T:=T) (r:=f) (z:=g) hm (T.stable_jet _ _ _ _)
      (hs.read_main hr hl ht a l i hx) (tap_jet hd ht₁ ht₂ hn))
  · have he : t + R.aux i ≤ h := by linarith only [(R.aux_range i).2]
    have hg := auxiliary (r:=f) (z:=g) (red i) (hi i) (hs.read_aux hl i hx) hn he
    simpa only [g,hz'] using hg

theorem available (hr : E.Typed I r) (hl : see L.series E t r ≤ U)
    (hm : m.Coprime v.resPrime.val)
    (hi : ∀ i, Function.Injective (fun y : V i => m • y))
    (hz : ∀ x, modO _ (z x) = x.1)
    (hz' : ∀ x i, red i (z x) = x.2 i)
    (ht : 0 ≤ t) :
    (B.extra T I (emb v) V R z).right (fun _ => E) ≤
      step U m (Env.atom I _) t h r z := by
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,?_⟩
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hx
  obtain ⟨h₃,h₄⟩ := World.sees_sup.mp h₁
  have h₅ := World.sees_tap.mp (World.sees_right.mp h₄).2
  exact hs.exposes hr hl hm hi hz hz' ht (World.sees_left.mp h₃).2 h₅.1 h₅.2
    (World.sees_tap.mp h₂).2

#print axioms available
end Supply
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
