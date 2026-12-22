import OrdersSweepLab

/-!
# Removing the positive scale from a sweep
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


theorem cold [Profiles] (P : System K) (v : FinPlace K) {Y Z : Test K E} (a : ℝ)
    (hY : Y.Pure) (hZ : Z.Pure)
    (hf : ∀ κ : ℝ, 0 < κ → ∀ L : ScaledModel v κ,
      (Y.read L).cost ≤ (Z.read L).cost + Asymptotic.const L.U a) :
    P.C.cost Y ≤ P.C.cost Z + a := by
  have e (κ : ℝ) (hk : 0 < κ) :
      (P.W v κ).cost Y ≤ (P.W v κ).cost Z + a := by
    transfer_price P.W_transfer v hk
    intro L
    rw [←Asymptotic.const_le (u:=L.U),map_add,L.const_testPrice,L.const_testPrice]
    exact hf κ hk L
  have h (κ : ℝ) (hk : 0 < κ) :
      P.C.cost Y ≤ P.C.cost Z + a + κ * (Y.fee / v.place.weight) := by
    linarith only [e κ hk,P.dom v hk hZ,P.pf_single v hk hY]
  have H : Continuous (fun κ => P.C.cost Z + a + κ * (Y.fee / v.place.weight)) :=
    by fun_prop
  open scoped Topology in
    simpa only [zero_mul,add_zero] using
      ge_of_tendsto (H.continuousWithinAt (x:=0) (s:=Set.Ioi (0:ℝ)))
        (show ∀ᶠ κ in 𝓝[>] (0:ℝ), P.C.cost Y ≤
          P.C.cost Z + a + κ * (Y.fee / v.place.weight) from
          eventually_mem_nhdsWithin.mono fun κ hk => h κ hk)

def matrixBill (M : Matrix R Y (𝓞 K)) (y : Z → X → Y → 𝓞 K)
    (hr : ∀ k a, E.Typed I (fun x => y k x a)) (d : R → ℝ) : Test K E :=
  ∑ i, ∑ k, Test.tap ⟨.full I,form M (y k) i,form_typed (hr k),0⟩ (d i)

theorem bill_read (hr : ∀ k a, E.Typed I (fun x => y k x a)) :
    (matrixBill M y hr d).read L = voices L.series E M y d := by
  have e (i : R) (k : Z) :
      (Test.tap ⟨.full I,form M (y k) i,form_typed (hr k),0⟩ (d i)).read L =
        see L.series E (d i) (form M (y k) i) := by
    refine Read.ext fun W w hw => ?_
    rw [Test.read_tap,Tap.sees_read,World.sees_tap]
    simp only [hw,true_and]
    exact World.hasTapMod_iff_at (c:=.full I)
      (hw.typed (f:=fun _ => form M (y k) i) (.of_forall fun _ => form_typed (hr k)))
      (hw.zero.map _)
  simp only [matrixBill,Test.read_sum,voices,e]

omit [NumberField K] [Fintype X] [Nonempty X] in
theorem bill_taps (hr : ∀ k a, E.Typed I (fun x => y k x a)) :
    (matrixBill M y hr d).Taps := by simp [matrixBill,Test.Taps]

#print axioms cold
#print axioms bill_read
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
