import OrdersSweepCold

/-!
# The C5 sweep estimate at scale zero, for independent pivot orders

The archimedean prediction and the short pivot witnesses are finite
algebraic inequalities. No limit-system auxiliary readings are retained.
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

variable [IsGalois ℚ K] [NeZero m] [Profiles]
variable {S₀ : Test K E}


theorem ReadyAt.predict (F : ReadyAt v red m j D₀) (P : System K)
    (hS : S.Pure) (hH : 0 ≤ H)
    (hp : ∀ i, ∀ j ∈ p i, idx j < idx i)
    (ho : ∀ i, ∀ j ∈ p i, d' i ≤ d' j)
    (ht : ∀ i, 0 ≤ d i) (hh : ∀ i, d i ≤ d' i) (he : ∀ i, d' i ≤ H)
    (hs : Predicted M p w D)
    (hf : ∀ k, Swaps (y k)) (hy : ∀ k x (σ : Emb K) a, ‖σ (y k x a)‖ ≤ exp (w a + q))
    (hr : ∀ k a, E.Typed I (fun x => y k x a))
    (hc : ∀ i σ, log m ≤ D i σ + q) (hd : ∀ i σ, D₀ ≤ D i σ + q - log m)
    (hb : ∀ κ : ℝ, 0 < κ → ∀ L : ScaledModel v κ, ∀ k a,
      see L.series E H (fun x => modO m (y k x a)) ≤ S.read L)
    (ha : ∀ k, B.Provided source I H S (y k))
    (hj : ∀ a l y, source a l y ≤ j)
    (hw : Pivots v.resPrime M p source target)
    (hc' : ∀ a l i, target a l i ≤ j) :
    P.C.cost (S + matrixBill M y hr d') ≤ P.C.cost (S + matrixBill M y hr d) +
      Fintype.card Z * I.mass * ∑ i, (d' i-d i) * B.unitCost target D m q i := by
  have pure (d : R → ℝ) : (S + matrixBill M y hr d).Pure := by
    rw [Test.Pure,Test.all_add]
    exact ⟨hS,(bill_taps hr).pure⟩
  refine cold P v _ (pure _) (pure _) fun κ hk L => ?_
  obtain ⟨P',b,T,hT,hF⟩ := F.realize B L hk H
  let W := (S + matrixBill M y hr d).read L
  have hU : S.read L ≤ W := by unfold W; rw [Test.read_add]; exact le_sup_left
  have hl (i k) : see L.series E (d i) (form M (y k) i) ≤ W := by
    unfold W; rw [Test.read_add,bill_read]
    exact le_sup_of_le_right ((le_sup (f:=fun k => see L.series E (d i) (form M (y k) i))
      (mem_univ k)).trans (le_sup (f:=fun i => univ.sup
        (fun k => see L.series E (d i) (form M (y k) i))) (mem_univ i)))
  have hi := hF.pivots hp ho ht hh he hs hf hy hr hc hd hl
    (fun k a => (hb κ hk L k a).trans hU)
    (fun k => (ha k).inputs hk hF hT hH hj hU) hw hc'
  have he' : (B.relative hk).unitCost target D m q = B.unitCost target D m q := by
    funext i
    simp only [unitCost,Credit,relative_length]
  rw [he'] at hi
  rw [Test.read_add,bill_read]
  exact (Read.cost_mono (sup_le_sup hU le_rfl)).trans hi

#print axioms ReadyAt.predict
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
