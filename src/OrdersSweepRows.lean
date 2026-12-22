import OrdersSweepLinear

/-!
# A full finite coordinate sweep

Predecessors can be any acyclic family ordered compatibly with target
heights. Joint readings from other sweeps need only enter via the baseline.
-/
set_option autoImplicit false
set_option maxHeartbeats 360000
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
variable (S : ∀ i, Quote A Gal(K/ℚ) C j (d i) (d' i))


def voices {ι : Type} {u : Ultrafilter ι} (L : Series u) (E : Env X) (M : Matrix R Y (𝓞 K)) (y : Z → X → Y → 𝓞 K)
    (d : R → ℝ) :=
  univ.sup fun i => univ.sup fun k => see L E (d i) (form M (y k) i)

def tariff (B : Bands v.resPrime A) (V : C → Type)
    (m : ℕ) (q : ℝ) (D : R → Emb K → ℝ) (i : R) :=
  (d' i-d i) * (∑ σ, (D i σ + q - log m + 10)) - B.discount V (S i)

omit [Fintype Z] [Fintype R] in
theorem prior {i : R} {k : Z} {W : Reading L.series E}
    (hprev : ∀ j ∈ p i, see L.series E (d' j) (form M (y k) j) ≤ W)
    (hp : ∀ j ∈ p i, d' i ≤ d' j) (j) (hj : j ∈ p i) :
    see L.series E (d' i) (form M (y k) j) ≤ W := by
  refine Read.le_iff.mpr fun W' x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp (hx.mono (hprev j hj))).2.cool (by simpa using hp j hj)

variable [NeZero m]

theorem Budgeted.rows (F : B.Budgeted T red m j H D₀)
    (hp : ∀ i, ∀ j ∈ p i, idx j < idx i)
    (ho : ∀ i, ∀ j ∈ p i, d' i ≤ d' j)
    (ht : ∀ i, 0 ≤ d i) (hh : ∀ i, d i ≤ d' i) (he : ∀ i, d' i ≤ H)
    (hs : Predicted M p w D)
    (hf : ∀ k, Swaps (y k)) (hy : ∀ k x (σ : Emb K) a, ‖σ (y k x a)‖ ≤ exp (w a + q))
    (hr : ∀ k a, E.Typed I (fun x => y k x a))
    (hc : ∀ i σ, log m ≤ D i σ + q) (hd : ∀ i σ, D₀ ≤ D i σ + q - log m)
    (hl : ∀ i k, see L.series E (d i) (form M (y k) i) ≤ U)
    (hb : ∀ i k, see L.series E (d' i) (modO m ∘ form M (y k) i) ≤ U)
    (ha : ∀ i k W, U ≤ W →
      (∀ j' ∈ p i, see L.series E (d' i) (form M (y k) j') ≤ W) →
        B.Supply T I red (S i) W (form M (y k) i)) :
    (U ⊔ voices L.series E M y d').cost ≤ U.cost +
      Asymptotic.const L.U (Fintype.card Z * I.mass * ∑ i, tariff S B V m q D i) := by
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  refine ordered (U:=U) (idx:=idx) (p:=p) (f:=fun i k => see L.series E (d' i) (form M (y k) i))
    (price:=fun i => I.mass * tariff S B V m q D i) hp ?_ univ (fun _ _ => subset_univ _)
  intro i k W hW hprev
  have hprev' := prior (y:=y) (p:=p) (d':=d') (i:=i) (k:=k) (M:=M) hprev (ho i)
  obtain ⟨G,typed,known⟩ := hs.forecast (hr k) hprev'
  exact F.step G (hf k) (hy k) (form_typed (hr k)) typed (ht i) (hh i) (he i)
    (hc i) (hd i) ((hl i k).trans hW) known ((hb i k).trans hW) (ha i k W hW hprev')

#print axioms Budgeted.rows
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
