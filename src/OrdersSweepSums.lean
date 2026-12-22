import OrdersSweepQuote
import OrdersSweepRebate

/-!
# Reading cost of an integral section
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

namespace Bands
variable (B : Bands p A)

open OAI.NumberTheory.Transcendence.Arith
variable {J : Type} [Fintype J] (τ : J → K →+* ℂ_[p])
variable {t h : ℝ}

variable {C : Type} [Fintype C]
variable (V : C → Type) [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]

variable (R : Quote A J C j t h)

local instance (priority:=low) tileFin : Fintype (Tile p K j (∀ i, V i)) :=
  Fintype.ofFinite _

variable {z : Tile p K j (∀ i, V i) → 𝓞 K}


def extra (z : Tile p K j (∀ i, V i) → 𝓞 K) :=
  see L (Env.atom I _) t id ⊔ (B.probe T I τ V R).read (noise T z)

theorem earns (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hτ : Function.Injective τ) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (he : B.base.hi * h ≤ b.energy) (ht : 0 ≤ t) (hh : t ≤ h)
    (hz : ∀ x, modO _ (z x) = x.1) :
    (see L (Env.atom I _) t z).cost + Asymptotic.const u (I.mass * B.discount V R) ≤
      (B.extra T I τ V R z).cost := by
  have hl : see L (Env.atom I _) t z ≤ see L (Env.atom I _) t id := by
    refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
    exact (World.sees_tap.mp hx).2.map (fun _ => z)
  have hf := (Strip.rect_flat (ht.trans hh) he).onBand
  have hd := B.saturation T I hs hj hz ⟨B.base,B.period,hf⟩
    (B.bound T I τ V R hs hj he ht hh)
  rw [extra,see,← raise_cool _ _ ht,Read.cost_raise _ ht,hd,add_comm]
  refine add_le_add ?_ (Read.cost_mono hl)
  rw [← scale_apply,scale_le]
  exact B.price T I τ V R hs hj hτ hu he ht hh

#print axioms earns
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
