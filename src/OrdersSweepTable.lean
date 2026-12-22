import OrdersSweepSelection

/-!
# Simultaneous sweep with pivot witnesses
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


omit [Fintype R] [Fintype Z] in
theorem linear_prefix {k : Z} {i : R}
    (hh : h ≤ H)
    (hp : ∀ a, see L.series E H (fun w => modO m (y k w a)) ≤ U) :
    see L.series E h (modO m ∘ form M (y k) i) ≤ U := by
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  have he : W.At (up H) (fun s ω a => modO m (y k (z s ω) a)) :=
    World.at_pi.mpr fun a => (World.sees_tap.mp (hz.mono (hp a))).2
  refine (he.of_factors ?_ : W.At (up H)
    (fun s ω => modO m (form M (y k) i (z s ω)))).cool (by simpa using hh)
  refine Eventually.of_forall fun s w w' eq => ?_
  simp only [form,Matrix.mulVec,dotProduct,map_sum,map_mul,congrFun eq]

def unitCost (B : Bands v.resPrime A) (target : A → Gal(K/ℚ) → R → ℕ)
    (D : R → Emb K → ℝ) (m : ℕ) (q : ℝ) (i : R) :=
  (∑ σ, (D i σ + q - log m + 10)) - B.Credit (fun a l => target a l i)

theorem Budgeted.pivots [IsGalois ℚ K] [NeZero m] (F : B.Budgeted T red m j H D₀)
    (hp : ∀ i, ∀ j ∈ p i, idx j < idx i)
    (ho : ∀ i, ∀ j ∈ p i, d' i ≤ d' j)
    (ht : ∀ i, 0 ≤ d i) (hh : ∀ i, d i ≤ d' i) (he : ∀ i, d' i ≤ H)
    (hs : Predicted M p w D)
    (hf : ∀ k, Swaps (y k)) (hy : ∀ k x (σ : Emb K) a, ‖σ (y k x a)‖ ≤ exp (w a + q))
    (hr : ∀ k a, E.Typed I (fun x => y k x a))
    (hc : ∀ i σ, log m ≤ D i σ + q) (hd : ∀ i σ, D₀ ≤ D i σ + q - log m)
    (hl : ∀ i k, see L.series E (d i) (form M (y k) i) ≤ U)
    (hb : ∀ k a, see L.series E H (fun x => modO m (y k x a)) ≤ U)
    (ha : ∀ k, B.Inputs T I source H U (y k))
    (hw : Pivots v.resPrime M p source target)
    (hc' : ∀ a l i, target a l i ≤ j) :
    (U ⊔ voices L.series E M y d').cost ≤ U.cost +
      Asymptotic.const L.U (Fintype.card Z * I.mass *
        ∑ i, (d' i-d i) * B.unitCost target D m q i) := by
  let R i := Quote.orders C j (fun a l => target a l i) (hh i)
  have e (i) : (d' i-d i) * B.unitCost target D m q i = tariff R B V m q D i := by
    rw [unitCost,tariff,mul_sub,show R i = _ from rfl,order_discount (V:=V) (hh i)
      (fun a l => hc' a l i)]
  simp only [e]
  exact F.rows R hp ho ht hh he hs hf hy hr hc hd hl
    (fun i k => linear_prefix (he i) (hb k))
    (fun i k _ hW => (ha k).resolve hw (hr k) (ht i) (hh i) (he i) hW)

#print axioms Budgeted.pivots
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
