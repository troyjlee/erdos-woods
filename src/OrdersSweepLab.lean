import OrdersDelivery
import OrdersSweepScope
import OrdersSweepTable

/-!
# From nominal deliveries to sweep inputs at every positive temperature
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


structure ReadyAt (v : FinPlace K) (red : ∀ i, 𝓞 K →+ V i) (m j : ℕ) (D₀ : ℝ) : Prop where
  unit : v.abv (discr K) = 1
  coprime : m.Coprime v.resPrime.val
  cancels : ∀ i, Function.Injective (fun y : V i => m • y)
  short : ∀ x : Tile v.resPrime K j (∀ i, V i), ∃ z : 𝓞 K,
    modO _ z = x.1 ∧ (∀ i, red i z = x.2 i) ∧ ∀ σ : Emb K, ‖σ (z:K)‖ ≤ exp D₀

omit [Fintype C] [∀ i, Finite (V i)] in
theorem ReadyAt.realize [IsGalois ℚ K] (ha : ReadyAt v red m j D₀)
    (B : Bands v.resPrime A) (L : ScaledModel v κ) (hk : 0 < κ) (H : ℝ) :
    ∃ (P : Prism v.resPrime K) (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ (B.relative hk).Budgeted T red m j H D₀ := by
  obtain ⟨P,hp⟩ := Jet.arithmetic_prism v
  obtain ⟨b,T,hT,he,hs,hn⟩ := Jets.available hp L hk
    ((B.relative hk).base.hi * H) (univ.sup B.shift) (2*j)
  exact ⟨P,b,T,hT,ha.unit,hn,fun a =>
    (le_sup (f:=B.shift) (mem_univ a)).trans hs,he,ha.coprime,ha.cancels,ha.short⟩

def Provided (B : Bands v.resPrime A) (source : A → Gal(K/ℚ) → Y → ℕ)
    (I : Sector) (H : ℝ) (S : Test K E) (x : X → Y → 𝓞 K) :=
  ∀ κ' : ℝ, 0 < κ' → ∀ a l y k, 0 < k → k ≤ source a l y →
    (fun u => x u y) ∈ deliveries S I κ' l (B.visible a) k H

omit [Fintype A] [Fintype C] [∀ i, Finite (V i)] [Fintype Y] in
theorem Provided.inputs (hk : 0 < κ) (ha : (B.relative hk).Budgeted T red m j H D₀)
    (hT : Ready T) (hH : 0 ≤ H) (hf : Provided B source I H S x)
    (hj : ∀ a l y, source a l y ≤ j)
    (hU : S.read L ≤ U) :
    (B.relative hk).Inputs T I source H U x := by
  intro a l y k h₁ h₂ W w hw
  have hm := Discount.supplied (c:=.full I) (hf κ hk a l y k h₁ h₂) hT (hw.mono hU)
  have he : 2*k ≤ b.n := (Nat.mul_le_mul_left 2 (h₂.trans (hj a l y))).trans ha.depths
  refine hm _ (ha.shifts a) he _ ?_
  have hc := (Strip.le_rect hH).mp (le_refl (Strip.rect b ((B.relative hk).band a) H))
  exact ⟨hc.2,fun r _ hn => hc.1 (fun hr => hn ((B.visible_scale hk a).mp hr))⟩

#print axioms ReadyAt.realize
#print axioms Provided.inputs
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
