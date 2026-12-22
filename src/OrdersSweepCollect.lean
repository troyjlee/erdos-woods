import OrdersSweepSums

/-!
# Unlocking the simultaneous reading on auxiliary residues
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

open OAI.NumberTheory.Transcendence.Arith Filter
variable {J : Type} [Fintype J] (τ : J → K →+* ℂ_[p])
variable {t h : ℝ}

variable {C : Type} [Fintype C]
variable (V : C → Type) [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]

variable (R : Quote A J C j t h)



variable {z : Tile p K j (∀ i, V i) → 𝓞 K}

attribute [local instance] tileFin
variable {W : World L} {x : W.Val (fun _ => Tile p K j (∀ i, V i))}

private theorem collected {D : ι → Type} [∀ i, Finite (D i)] [∀ i, AddCommGroup (D i)]
    {x : W.Val D} {F : Type} {S : Finset F} {f : F → BProbe L I D}
    (h : W.Has (Probe.tap 0 : Probe L I D) x)
    (hF : ∀ i ∈ S, W.Has (f i).raw x) :
    W.Has (S.sup f).raw x := by
  have hc : W.Supplies (.full I) ⊥ x := World.supplies_bot.mpr h
  exact World.supplies_full.mp ((World.supplies_finset_sup hc).mpr fun i hi =>
    World.supplies_full.mpr (hF i hi))

theorem collect (ht : 0 ≤ t) (ha : W.Assigns (fun _ => Env.atom I _) x)
    (hf : W.At (up t) x)
    (h₁ : ∀ a l (i : Fin j),
      W.Has (T.jet I (B.shift a,τ l) (i.val+1) (B.rates R.main b t a l i)).raw
        (fun d ω => (noise T z d (x d ω)).1))
    (h₂ : ∀ i, W.At (up (t + R.aux i)) (fun d ω => (x d ω).2 i)) :
    W.Sees (B.extra T I τ V R z) x := by
  refine World.sees_sup.mpr ⟨World.sees_tap.mpr ⟨ha,hf⟩,?_⟩
  rw [probe,read_paired,World.sees_sup]
  constructor
  · have H : W.Has (Probe.tap 0 : Probe L I T.X) (fun d ω => (noise T z d (x d ω)).1) :=
      World.has_tap.mpr ⟨ha.typed (f:=fun d y => (noise T z d y).1) (Eventually.of_forall fun _ => Env.typed_atom),
        ha.zero.map (fun d y => (noise T z d y).1)⟩
    refine sees_read.mpr ⟨ha, collected I H (fun a _ => collected I H (fun l _ =>
      collected I H (fun i _ => h₁ a l i)))⟩
  · have H : W.Has (Probe.tap 0 : Probe L I (fun _ => ∀ i, V i)) (fun d ω => (x d ω).2) :=
      World.has_tap.mpr ⟨ha.typed (Eventually.of_forall fun _ => Env.typed_atom),
        ha.zero.map (fun _ y => y.2)⟩
    refine sees_read.mpr ⟨ha,collected I H (fun i _ => has_pull.mpr ⟨H,?_⟩)⟩
    rw [raw_tap (add_nonneg ht (R.aux_range i).1)]
    exact World.has_tap.mpr
      ⟨ha.typed (f:=fun _ y => y.2 i) (Eventually.of_forall fun _ => Env.typed_atom),h₂ i⟩

#print axioms collect
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
