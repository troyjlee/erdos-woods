import OrdersSweepFans
import OrdersSweepSaturation
import OAI.NumberTheory.Beal.JetBounds.Sweep

/-!
# Pricing a table of variable jet depths

Strips can be placed on different shifts when their underlying bands
remain disjoint within the common base period. The starting level t is
removed before computing the rebate.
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


def grid (f : A → J → Fin j → Strip b) :=
  univ.sup fun a => univ.sup fun l => layers T I (B.shift a,τ l) (f a l)

theorem to_slice {f : Strip b} {a : A} (hf : f.On (B.band a))
    (hc : f.Ceil h) (hg : g.Flat B.base h) :
    f ≤ B.slice (some a) g := by
  intro r
  by_cases hr : r ∈ B.band a
  · rw [B.slice_here (a:=some a) hr, hg.of_mem (B.under a hr)]
    exact hc r ((B.band a).mem_pos hr)
  rw [hf hr]
  exact Strip.nonneg ..

theorem above (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    {f : A → J → Fin j → Strip b}
    (hf : ∀ a l i, f a l i ≤ B.slice (some a) g) :
    B.grid T I τ f ≤ B.bundle T I j g := by
  refine Finset.sup_le fun a _ => le_trans ?_
    (le_sup (f:=fun d => T.block I (B.offset d) j (B.slice d g)) (mem_univ (some a)))
  refine Finset.sup_le fun l _ => ?_
  exact (layers_le T I (s:=(B.shift a,τ l)) (hs a) hj (hf a l)).trans (T.jet_le_block I _ _ _)

theorem below (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hτ : Function.Injective τ) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    {f : A → J → Fin j → Strip b}
    (hf : ∀ a l i, f a l i ≤ B.slice (some a) g) :
    (∑ a, ∑ l, ∑ i, (f a l i).area) ≤ (B.grid T I τ f).cap := by
  rw [grid,cap_sum T I _ (fun a => B.slice (some a) g) _
    (fun _ _ _ _ hn => B.separated g (fun e => hn (Option.some.inj e))) ?_]
  · exact Finset.sum_le_sum fun a _ => fan_cost T I (hs a) hj hτ hu (f a) _
  · intro a _
    refine Finset.sup_le fun l _ => ?_
    exact (layers_le T I (s:=(B.shift a,τ l)) (hs a) hj (hf a l)).trans (T.jet_le I _ _ _)

def rates (δ : A → J → Fin j → ℝ) (b : Budget p) (t : ℝ) :=
  fun a l i => Strip.rect b (B.band a) (t + δ a l i)

theorem cooled (δ : A → J → Fin j → ℝ) (ht : 0 ≤ t) :
    (B.grid T I τ (B.rates δ b t)).cool t =
      B.grid T I τ (fun a l i => (B.rates δ b t a l i).cool t) := by
  simp only [grid,layers,cool_finset_sup,T.jet_cool _ _ _ _ ht]

omit [Fintype A] [Fintype J] in
theorem rectangular (he : B.base.hi * h ≤ b.energy)
    (ht : 0 ≤ t) (δ : A → J → Fin j → ℝ) (hδ : ∀ a l i, δ a l i ∈ Set.Icc 0 (h-t))
    (a l i) : ((B.rates δ b t a l i).cool t).Flat (B.band a) (δ a l i) := by
  have e := hδ a l i
  have ht' := add_nonneg ht e.1
  have hb : (B.band a).hi * (t+δ a l i) ≤ b.energy :=
    (mul_le_mul (Band.le_iff.mp (B.under a)).2 (by linarith only [e.2] : t+δ a l i ≤ h)
      ht' B.base.hi_pos.le).trans he
  simpa only [rates,add_sub_cancel_left,max_eq_left e.1] using
    ((Strip.rect_flat ht' hb).cool ht)

#print axioms below
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
