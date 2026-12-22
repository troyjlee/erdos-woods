import OrdersSweepGrid
import OrdersSweepAux

/-!
# The metered rebate from local orders and reductions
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


structure Quote (A J C : Type) (j : ℕ) (t h : ℝ) where
  main : A → J → Fin j → ℝ
  aux : C → ℝ
  main_range : ∀ a l i, main a l i ∈ Set.Icc 0 (h-t)
  aux_range : ∀ i, aux i ∈ Set.Icc 0 (h-t)

variable (R : Quote A J C j t h)

def discount : ℝ :=
  (∑ a, ∑ l, ∑ i, (B.band a).len * R.main a l i) + residueCredit V R.aux

def probe :=
  paired (B.grid T I τ (B.rates R.main b t)) (auxTap V L I (fun i => t + R.aux i))

theorem corrected (ht : 0 ≤ t) :
    (B.probe T I τ V R).cool t =
      paired (B.grid T I τ (fun a l i => (B.rates R.main b t a l i).cool t))
        (auxTap V L I R.aux) := by
  simp only [probe,paired,cool_sup,cool_pull,B.cooled T I τ R.main ht,
    cool_auxTap V L I ht (fun i => (R.aux_range i).1)]

omit [Fintype J] [Fintype C] in
theorem fits {a l i} (he : B.base.hi * h ≤ b.energy)
    (ht : 0 ≤ t) (hh : t ≤ h) :
    (B.rates R.main b t a l i).cool t ≤
      B.slice (some a) (Strip.rect b B.base h) := by
  have H := B.rectangular he ht R.main R.main_range a l i
  exact B.to_slice H.onBand
    (H.ceil.mono ((R.main_range a l i).2.trans (sub_le_self h ht)))
    (Strip.rect_flat (ht.trans hh) he)

theorem bound (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (he : B.base.hi * h ≤ b.energy) (ht : 0 ≤ t) (hh : t ≤ h) :
    (B.probe T I τ V R).cool t ≤
      B.joint T I (∀ i, V i) j (Strip.rect b B.base h) := by
  rw [corrected T I B τ V R ht,joint,avg_flat B.period (Strip.rect_flat (ht.trans hh) he)]
  exact cap_paired_mono (B.above T I τ hs hj (fun _ _ _ => B.fits R he ht hh))
    (auxTap_le V L I fun i => (R.aux_range i).2.trans (sub_le_self h ht))

theorem price (hs : ∀ a, B.shift a ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hτ : Function.Injective τ) (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (he : B.base.hi * h ≤ b.energy) (ht : 0 ≤ t) (hh : t ≤ h) :
    B.discount V R ≤ ((B.probe T I τ V R).cool t).cap := by
  rw [corrected T I B τ V R ht,cap_paired,cap_auxTap V L I (fun i => (R.aux_range i).1)]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (B.below T I τ hs hj hτ hu (fun _ _ _ => B.fits R he ht hh))
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ =>
    (B.rectangular he ht R.main R.main_range a l i).area.ge

#print axioms bound
#print axioms price
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
