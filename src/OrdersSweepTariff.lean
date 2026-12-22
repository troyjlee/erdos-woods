import OrdersSweepGain

/-!
# C5. One sweep step with simultaneous rebates

The setup of auxiliary residue taps and their bounded section is independent
of the row to be raised and of the particular rebates that are claimed.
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
variable {R : Quote A Gal(K/ℚ) C j t h}
variable {X : Type} [Fintype X] [Nonempty X] {E : Env X}
variable {U : Reading L.series E} {r : X → 𝓞 K}

open Real
variable {H D₀ q : ℝ}
variable {Y : Type} [Fintype Y] {D : Emb K → ℝ} {y : X → Y → 𝓞 K}
variable {w : Y → ℝ}

structure Budgeted (B : Bands v.resPrime A) (T : Frame L.series P b)
    (red : ∀ i, 𝓞 K →+ V i) (m j : ℕ) (H D₀ : ℝ) : Prop where
  unit : v.abv (discr K) = 1
  depths : 2*j ≤ b.n
  shifts : ∀ a, B.shift a ≤ b.shifts
  energy : B.base.hi * H ≤ b.energy
  coprime : m.Coprime v.resPrime.val
  cancels : ∀ i, Function.Injective (fun y : V i => m • y)
  short : ∀ x : Tile v.resPrime K j (∀ i, V i), ∃ y : 𝓞 K,
    modO _ y = x.1 ∧ (∀ i, red i y = x.2 i) ∧ ∀ σ : Emb K, ‖σ (y:K)‖ ≤ exp D₀

variable [NeZero m]

theorem Budgeted.step (S : B.Budgeted T red m j H D₀)
    (F : Forecast y r w D)
    (hf : Swaps y) (hy : ∀ x (σ : Emb K) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (hr : E.Typed I r) (hp : E.Typed I F.predict)
    (ht : 0 ≤ t) (hh : t ≤ h) (he : h ≤ H)
    (hc : ∀ σ, log m ≤ D σ + q) (hd : ∀ σ, D₀ ≤ D σ + q - log m)
    (hl : see L.series E t r ≤ U)
    (ha : see L.series E h F.predict ≤ U)
    (hb : see L.series E h (modO m ∘ r) ≤ U)
    (hs : B.Supply T I red R U r) :
    (U ⊔ see L.series E h r).cost ≤ U.cost +
      Asymptotic.const L.U (I.mass *
        ((h-t) * (∑ σ, (D σ + q - log m + 10)) - B.discount V R)) := by
  let _ := tileFin (p:=v.resPrime) (j:=j) (K:=K) V
  choose z hz hz' hsize using S.short
  have hb₀ := hs.available hr hl S.coprime S.cancels hz hz' ht
  have he' := (mul_le_mul_of_nonneg_left he B.base.hi_pos.le).trans S.energy
  have hd' := B.earns T I (emb v) V R S.shifts S.depths (emb_inj v)
    ((discr_norm v).trans S.unit) he' ht hh hz
  rw [mul_sub,← mul_assoc]
  exact F.deduct hf hy (fun x σ => (hsize x σ).trans (exp_le_exp.mpr (hd σ)))
    hr hp Env.typed_atom hh hc hl ha hb hb₀ hd'

#print axioms Budgeted.step
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
