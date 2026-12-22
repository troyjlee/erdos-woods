import OrdersSweepCold

/-! # Monotonicity and change of integral basis at constant depth -/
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
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}

open Real
variable {H D₀ q : ℝ}
variable {Y R Z : Type} [Fintype Y] [Fintype R] [Fintype Z]
variable {D : R → Emb K → ℝ} {y : Z → X → Y → 𝓞 K}
variable {w : Y → ℝ} {M : Matrix R Y (𝓞 K)} {p : R → Finset R}
variable {d d' : R → ℝ} {idx : R → ℕ}

variable {P₀ : R → Finset R} {x : X → Y → 𝓞 K}
variable {source : A → Gal(K/ℚ) → Y → ℕ}
variable {target : A → Gal(K/ℚ) → R → ℕ}

open Discount WindowPrice
variable {S : Test K E}

open scoped Matrix

theorem voices_mono (h : d ≤ d') :
    voices L.series E M y d ≤ voices L.series E M y d' := by
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sup_mono_fun
  intro k _
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  exact (World.sees_tap.mp hz).2.cool (by simpa using h i)

theorem voices_mul (N : Matrix A R (𝓞 K)) :
    voices L.series E (N*M) y (fun _ => t) ≤ voices L.series E M y (fun _ => t) := by
  refine Finset.sup_le fun i _ => Finset.sup_le fun k _ => ?_
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  have hr : W.At (up t) (fun s w j => form M (y k) j (z s w)) := by
    refine World.at_pi.mpr fun j => ?_
    have h₁ := ((World.sees_finset_sup.mp
      ((World.sees_finset_sup.mp hz).2 j (mem_univ _))).2 k (mem_univ _))
    exact (World.sees_tap.mp h₁).2
  rw [show form (N*M) (y k) i =
    (fun x => (N *ᵥ (fun j => form M (y k) j x)) i) from
      funext fun x => by simp only [form,Matrix.mulVec_mulVec]]
  exact hr.map (fun _ a => (N *ᵥ a) i)

theorem voices_equal [DecidableEq Y] (N : Matrix Y R (𝓞 K)) (he : N*M = 1) :
    voices L.series E M y (fun _ => t) =
      voices L.series E (1 : Matrix Y Y (𝓞 K)) y (fun _ => t) := by
  apply le_antisymm
  · simpa only [Matrix.mul_one] using
      (voices_mul (M:=(1 : Matrix Y Y (𝓞 K))) (y:=y) (E:=E) (L:=L) (t:=t) M)
  · simpa only [he] using (voices_mul (M:=M) (y:=y) (E:=E) (L:=L) (t:=t) N)

variable [Profiles] (P : System K) (hr : ∀ k a, E.Typed I (fun x => y k x a))

theorem bill_mono (h : d ≤ d') :
    P.C.cost (S + matrixBill M y hr d) ≤ P.C.cost (S + matrixBill M y hr d') := by
  transfer_price P.C_transfer
  intro L
  rw [←Asymptotic.const_le (u:=L.U),L.const_testPrice,L.const_testPrice,
    Test.read_add,Test.read_add,bill_read,bill_read]
  exact Read.cost_mono (sup_le_sup le_rfl (voices_mono h))

theorem bill_equal [DecidableEq Y] (N : Matrix Y R (𝓞 K)) (he : N*M = 1) :
    P.C.cost (S + matrixBill M y hr (fun _ => t)) =
      P.C.cost (S + matrixBill (1 : Matrix Y Y (𝓞 K)) y hr (fun _ => t)) := by
  apply le_antisymm <;> transfer_price P.C_transfer <;> intro L <;>
    rw [←Asymptotic.const_le (u:=L.U),L.const_testPrice,L.const_testPrice,
      Test.read_add,Test.read_add,bill_read,bill_read,voices_equal N he]

#print axioms bill_mono
#print axioms bill_equal
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
