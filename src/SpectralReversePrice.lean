import SpectralPairedFace
import SpectralSelectForward

/-!
# The price of every inverse reading at the chosen level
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
open ErdosWoods.Comparison.Orders.Metric Tree.Polar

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

variable (e : Opposite W S q f D h H ε G Q)
    (ha : Function.Injective (Sum.elim a x))
    (hc : column M A (symbol ∘ Sum.elim a x) (penalty ∘ Sum.elim a x) =
      fun i => log (Paired.scales S i))
    (hb : ∀ i l j, multiplicity A (symbol ∘ a) i l j = 0)
include hs hS hg hi hH hh hr ha hc hb

omit [Fintype L] in
theorem reverse_le :
    C.value (Sum.elim a x) (Paired.extend (e.T*W)) (Paired.depth h H) ≤
      backward (Opposite.logs W S) h H v
        (fun i => finrank ℚ K * log (Q i)) (finrank ℚ K * ε) + τ := by
  let F := Paired.face e hs hS hg hi hH hh hr hc hb P
  have ht : F.score v ≤ _ := Paired.face_upper e hs hS hg hi hH hh hr hc hb (P:=P) v
  exact (C.bound _ ha F).trans (add_le_add ht le_rfl)

#print axioms reverse_le

end SelectedCost
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
