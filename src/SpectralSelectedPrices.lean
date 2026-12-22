import SpectralDirectFace
import SpectralMixedScore
import SpectralSelectedCost

/-!
# Prices for shortened pure readings and perturbed mixed readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

namespace SelectedCost
open ErdosWoods.Comparison.Orders.Metric

variable {R : Type} [Fintype R] [LinearOrder R]
    {G : ℕ} {x a z : R → α} {h S : R → ℝ} {v τ ε : ℝ}
    {W : Matrix R R (𝓞 K)}
    {L : Type} [Fintype L] {q : L → R → ℕ}
    {f : L → R ≃ R} {D : L → Matrix R R (𝓞 K)}
    {Q : R → ℕ}

variable (C : SelectedCost M A P symbol penalty H (4*(G:ℝ)^5) v τ)
    (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ G)
    (hg : 1 ≤ (G:ℝ)) (hi : Fintype.card (R ⊕ R) ≤ (G:ℝ))
    (hH : 0 ≤ H) (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)

variable (hm : W.det = 1) (hM : Short W (exp ((G:ℝ)^4)))

include hS hg hh hr hm hM

include hs in
theorem pure_le (hx : Function.Injective x)
    (hl : Fintype.card R ≤ (G:ℝ))
    (hc : column M A (symbol ∘ x) (penalty ∘ x) = fun i => log (S i))
    (g : ι → Gal(K/ℚ) → R ≃ R)
    (hw : ∀ a l, Tensor.Witness P W earlier (multiplicity A (symbol ∘ x) a l)
      (Direct.counts g A (symbol ∘ x) a l)) :
    C.value x W h ≤ forward (Opposite.logs W S) (mass M (Direct.counts g A (symbol ∘ x))) h v + τ := by
  let F := Direct.face W S h g hm hs hM hS hg hl hh hr hc hw
  have ht : F.score v = _ := Direct.face_forward W S h g hm hs hM hS hg hl hh hr hc hw v
  exact (C.bound _ hx F).trans_eq (congrArg (· + τ) ht)

include hi hH in
theorem mixed_le (hx : Function.Injective (Sum.elim x z))
    (l : ℝ) (ht : |l| ≤ G) (h₁ : ∀ i, 1 ≤ S i)
    (hc : column M A (symbol ∘ Sum.elim x z) (penalty ∘ Sum.elim x z) =
      fun i => log (Mixed.scales S l i))
    (hb : ∀ i g j, multiplicity A (symbol ∘ z) i g j = 0) :
    C.value (Sum.elim x z) (Mixed.extend W) (Mixed.depth h) ≤
      (∑ i, h i * (v + Opposite.logs W S i)) + Mixed.error R K H l + τ := by
  let F := Mixed.face W S l h H hm h₁ hM hS ht hg hi hh hr hH hc hb P
  have hv : F.score v ≤ _ :=
    Mixed.face_upper W S l h H hm h₁ hM hS ht hg hi hh hr hH hc hb (P:=P) v
  exact (C.bound _ hx F).trans (add_le_add hv le_rfl)

#print axioms pure_le
#print axioms mixed_le

end SelectedCost
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
