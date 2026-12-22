import OrdersRawRise

/-!
# Calibration from above with arbitrary markers

Subtracting the marker budgets removes precisely the common depth
times their total marked length. The remaining slope is governed by
the actual sizes of the leaf alphabets.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

namespace Raw
variable {z : Raw K b A q} {C : Circuit K b A q}
  {E : s.Leaf → b → b → 𝓞 K} {B : Finset s.Leaf}

open Real Filter Profile
variable {v : FinPlace K} {L : ScaledModel v κ} {W : World L.series} {w : Signal W X}
  {m : ℕ} {H d : ℝ}
  {μ : Type} [Fintype μ] {F : μ → Mark K Unit s}

def test (C : Circuit K b A q) (z : Raw K b A q) (F : μ → Mark K Unit s)
    (m : ℕ) (H d t u : ℝ) :=
  z.solo F d + C.bothTaps m t u + C.background H

theorem Uses.read_price (hz : z.Uses E C)
    (L : ScaledModel v κ) [L.WindowLaws] (F : μ → Mark K Unit s) (m : ℕ) [NeZero m]
    (hu : 0 ≤ u) (hh : u ≤ H) (ht : u ≤ t) (hd : u ≤ d) :
    ((test C z F m H d t u).read L).UB ((C.background H).read L)
      (Asymptotic.const L.U (budget q b F (d-u) + (t-u)*Circuit.headRate I K b m +
        u*z.leafPrice)) := by
  have h₁ := z.marker_price L F hd
  have h₂ := front_price L C m ht
  have h₃ := (z.all_upper L hu).sup_left ((C.background H).read L)
  rw [sup_bot_eq] at h₃
  have hr : (C.literal u).read L ≤ (C.background H).read L ⊔ z.all L u := by
    refine Read.le_iff.mpr fun W w hw => ?_
    rw [World.sees_sup] at hw
    exact hz.upper hu hh hw.1 hw.2
  rw [test,Test.read_add,Test.read_add,map_add,map_add]
  exact (((h₁.sup h₂).sup_right _).mono le_rfl
    (sup_le (sup_le le_sup_right hr) le_sup_left)).trans h₃

theorem budget_linear (q : Direction η s I) (F : μ → Mark K Unit s)
    (b : Type) [Fintype b] (d u : ℝ) :
    budget q b F (d-u) = budget q b F d - u*budget q b F 1 := by
  unfold budget
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Uses.ceiling (hz : z.Uses E C)
    (P : System K) (F : μ → Mark K Unit s) (m : ℕ) [NeZero m]
    (hu : 0 ≤ u) (hh : u ≤ H) (ht : u ≤ t) (hd : u ≤ d) :
    Shadow.net P (C.background H) (test C z F m H d t u) (budget q b F d) ≤
      u*(z.leafPrice - budget q b F 1) + (t-u)*Circuit.headRate I K b m := by
  have := Cone.costs
  have := bose
  have := profiles
  have h := P.C_transfer.cost_le_of_ub (fun L => hz.read_price L F m hu hh ht hd)
  rw [budget_linear] at h
  unfold Shadow.net
  linarith only [h]

#print axioms Uses.ceiling
end Raw
end ErdosWoods.Comparison.Orders.Tree
