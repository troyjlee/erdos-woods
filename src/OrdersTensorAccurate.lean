import OrdersTensorPress
import OrdersSweepNormal
import OrdersTensorBracket

/-! # Normalized comparison on the complete product of alphabets -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount
variable {U₀ : Finset (Fin n)} {pick : Fin n → Fin c}
    {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {X : Type} [Fintype X] [Nonempty X] {E : Env X}
    {d : Type} [Fintype d] {β : Basis d ℤ (𝓞 K)}
    {xx : α → Raw K m E dir} {p : α → Track n c k}
    {hh : 0 ≤ ε} {bb : V.Clear H}
    {S : Test K E} {Z : V.Display n c H g} {u : ℝ}
    {sym : α → Fin n → Fin (k+1)}
    {cost : Fin n → ι → Gal(K/ℚ) → α → ℕ}

variable {Y R : Fin n → Type} [∀ a, Fintype (R a)] [∀ a, Fintype (Y a)]
    {W : ∀ a, Matrix (R a) (Y a) (𝓞 K)}
    {micro : ∀ a, ι → Gal(K/ℚ) → Y a → ℕ}
    {credit : ∀ a, ι → Gal(K/ℚ) → R a → ℕ}
    {pred : ∀ a, R a → Finset (R a)} {idx : ∀ a, R a → ℕ}

open NumberField Sweep.Bands ProbeCalculus
variable {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}
    {ℓ j : ℕ} [NeZero ℓ] {D₀ q₀ : ℝ}
    {train : (∀ a, Y a) → Track n c k}
    {letters : ∀ a, Y a → Fin (k+1)}
    {wgt : ∀ a, Y a → ℝ}
    {logs : ∀ a, R a → Sweep.Emb K → ℝ}
    {d₁ d₂ : (∀ a, R a) → ℝ}


open Implementation Shadow
variable (A₀ : Method β m s) (src : (∀ a, Y a) → Source K m dir) {N : ℝ}


variable [Nonempty m] [∀ a, Nonempty (R a)] {L₁ L₂ eps B : ℝ}
    {reference : (∀ a, Y a) → ℝ} {target : (∀ a, R a) → ℝ}

theorem press_accurate [IsGalois ℚ K] [Profiles] (G : System K)
    (F : ReadyAt (V.clock.site none) red ℓ j D₀)
    (hmesh : V.Clear H) (ht' : t ≤ N)
    (h : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hleg : ∀ y a, a ∈ U₀ → (a,pick a,letters a (y a)) ∈ train y)
    (hp : ∀ a i j, j ∈ pred a i → idx a j < idx a i)
    (hW : ∀ a ∈ U₀, ∀ z l, Tensor.Witness (V.clock.site none).resPrime
      (W a) (pred a) (readings A letters a z l) (credit a z l))
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (hB : ∀ a ∈ U₀, ∀ z l i, credit a z l i ≤ j)
    (hP : ∀ a, Predicted (W a) (pred a) (wgt a) (logs a))
    (hy : ∀ a, A₀.length (V.sources β src train a) + log (ModO.repConstant β + 1) ≤
      Tensor.depth wgt a + q₀)
    (hD : ∀ (i : ∀ a, R a) σ, log ℓ ≤ (∑ a, logs a (i a) σ) + q₀)
    (hE : ∀ (i : ∀ a, R a) σ, D₀ ≤ (∑ a, logs a (i a) σ) + q₀ - log ℓ)
    (hcard : ∀ a, Fintype.card (Y a) = Fintype.card (R a))
    (W' : ∀ a, Matrix (Y a) (R a) (𝓞 K)) (hW' : ∀ a, W' a * W a = 1)
    (hsum : ∑ i, target i = ∑ y, reference y)
    (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂) (h₃ : ∀ i, target i ≤ L₁)
    (hfee : ∀ i, V.fee U₀ credit logs q₀ ℓ i ≤ target i + L₂)
    (hfull : ∀ y z, 0 ≤ z → z ≤ u →
      |V.full β A₀ (src y) (train y) hh Z G t N u z ℓ -
        Fintype.card m * I.mass * (B + z*reference y)| ≤ Fintype.card m * I.mass * eps) :
    Accurate (Tensor.past pred) u eps L₁ L₂
      (normalized (Fintype.card m * I.mass) B
        (V.press β A₀ src train hh Z G t N u ℓ (Tensor.box W))) target := by
  have hm₀ : 0 < (Fintype.card m : ℝ) * I.mass :=
    mul_pos (by exact_mod_cast Fintype.card_pos) I.mass_pos
  have hcard' : Fintype.card (∀ a, Y a) = Fintype.card (∀ a, R a) := by
    rw [Fintype.card_pi,Fintype.card_pi]
    exact prod_congr rfl (fun a _ => hcard a)
  refine normalize_accurate hm₀ hcard' hsum h₁ h₂ h₃ hfee ?_ hfull ?_ ?_
  · exact V.press_full β A₀ src train hh Z G t N u ℓ _ _ (Tensor.inverse W' W hW')
  · exact fun _ _ hx => V.press_mono β A₀ src train hh Z G t N u ℓ _ hx
  · exact fun _ _ hx hv hxy => V.press_sweep A₀ src G F hmesh ht' h hpad hu ht hleg hp hW
      hj hm hB hP hy hD hE hv.2 (fun i => (hx.1 i).1) hxy (fun i => (hv.1 i).2)

#print axioms press_accurate
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
