import OrdersSweepSubtract

/-!
# Local supplies for a single sweep coordinate

Only a positive extra depth must be supplied. At depth zero the known
literal at the floor supplies each demanded jet and residue itself.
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


structure Supply (B : Bands v.resPrime A) (T : Frame L.series P b) (I : Sector)
    (red : ∀ i, 𝓞 K →+ V i) (R : Quote A Gal(K/ℚ) C j t h)
    (U : Reading L.series E) (r : X → 𝓞 K) : Prop where
  main : ∀ (a : A) (l : Gal(K/ℚ)) (i : Fin j), 0 < R.main a l i →
    ∀ (W : World L.series) (x : W.Val (fun _ => X)), W.Sees U x →
      W.Supplies (.full I)
        (T.jet I (B.shift a,emb v l) (i.val+1) (B.rates R.main b t a l i))
        (T.push W (fun d ω => r (x d ω)))
  aux : ∀ i : C, 0 < R.aux i → see L.series E (t + R.aux i) (red i ∘ r) ≤ U

namespace Supply
variable (hs : B.Supply T I red R U r)
include hs
omit [Fintype A] [Fintype C] [∀ i, Finite (V i)]

theorem read_main (hr : E.Typed I r) (hl : see L.series E t r ≤ U)
    (ht : 0 ≤ t) (a : A) (l : Gal(K/ℚ)) (i : Fin j)
    {x : W.Val (fun _ => X)} (hx : W.Sees U x) :
    W.Supplies (.full I)
      (T.jet I (B.shift a,emb v l) (i.val+1) (B.rates R.main b t a l i))
      (T.push W (fun d ω => r (x d ω))) := by
  rcases (R.main_range a l i).1.eq_or_lt with hn|hn
  · have he : (B.rates R.main b t a l i).Ceil t := by
      rw [rates,← hn,add_zero]
      exact ((Strip.le_rect ht).mp le_rfl).2
    exact tap_jet he (hx.assigns.typed (.of_forall fun _ => hr))
      (hx.assigns.zero.map (fun _ => r)) (World.sees_tap.mp (hx.mono hl)).2
  exact hs.main a l i hn _ _ hx

theorem read_aux (hl : see L.series E t r ≤ U) (i : C) {x : W.Val (fun _ => X)}
    (hx : W.Sees U x) :
    W.At (up (t+R.aux i)) (fun d ω => red i (r (x d ω))) := by
  rcases (R.aux_range i).1.eq_or_lt with hn|hn
  · rw [← hn,add_zero]
    exact (World.sees_tap.mp (hx.mono hl)).2.map (fun _ => red i)
  exact (World.sees_tap.mp (hx.mono (hs.aux i hn))).2

end Supply

#print axioms Supply.read_main
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
