import SpectralMeanRead

/-!
# Reindex and split the selected letters in a fixed context
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)
variable (r' : L → α) (W' : Matrix L L (𝓞 K)) (a' : L → ℝ)
  (t N u z : ℝ) (ℓ : ℕ)

omit [Nonempty α] [Nonempty m] in
theorem observed_reindex (e : L ≃ R) :
    D.observed p b V β A₀ x hh Z G r t N u z ℓ W a =
      D.observed p b V β A₀ x hh Z G (r ∘ e) t N u z ℓ (W.submatrix e e) (a ∘ e) := by
  let E := Equiv.prodCongr (Equiv.refl (slices p α)) e
  have he : (D.runMatrix p W).submatrix E E = D.runMatrix p (W.submatrix e e) := rfl
  exact V.press_submatrix β A₀ _ _ hh Z G t N u ℓ E E he (d₁:=D.runDepth p z a)

omit [Nonempty α] [Nonempty m] in
theorem observed_sum (y : R ⊕ L → α) :
    D.observed p b V β A₀ x hh Z G y t N u z ℓ
      (Matrix.fromBlocks W 0 0 W') (Sum.elim a a') =
    D.observed p b V β A₀ x hh Z G (fun i => y (.inl i)) t N u z ℓ W a +
      D.observed p b V β A₀ x hh Z G (fun i => y (.inr i)) t N u z ℓ W' a' := by
  let E := (Equiv.prodSumDistrib (slices p α) R L).symm
  have he : (D.runMatrix p (Matrix.fromBlocks W 0 0 W')).submatrix E E =
      Matrix.fromBlocks (D.runMatrix p W) 0 0 (D.runMatrix p W') := by
    apply Matrix.ext
    rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩)
    · rfl
    · change (0:𝓞 K) * D.context p i k = 0
      exact zero_mul _
    · change (0:𝓞 K) * D.context p i k = 0
      exact zero_mul _
    · rfl
  exact V.press_sum β A₀ _ _ hh Z G t N u ℓ E E he (d₁:=D.runDepth p z (Sum.elim a a'))


variable [DecidableEq R] [DecidableEq L]

omit [Nonempty α] [Nonempty m] [Nonempty J] in
theorem meanRead_reindex (e : L ≃ R) :
    D.meanRead p b V β A₀ x hh Z G moduli r t N u z W a =
      D.meanRead p b V β A₀ x hh Z G moduli (r ∘ e) t N u z (W.submatrix e e) (a ∘ e) := by
  apply expect_congr rfl
  intro j _
  unfold readAt changeAt
  rw [observed_reindex (e:=e) (W:=W),observed_reindex (e:=e) (W:=1),
    Matrix.submatrix_one_equiv]
  rfl

omit [Nonempty α] [Nonempty m] [Nonempty J] in
theorem meanRead_sum (y : R ⊕ L → α) :
    D.meanRead p b V β A₀ x hh Z G moduli y t N u z
      (Matrix.fromBlocks W 0 0 W') (Sum.elim a a') =
    D.meanRead p b V β A₀ x hh Z G moduli (fun i => y (.inl i)) t N u z W a +
      D.meanRead p b V β A₀ x hh Z G moduli (fun i => y (.inr i)) t N u z W' a' := by
  unfold meanRead
  rw [←expect_add_distrib]
  apply expect_congr rfl
  intro j _
  have hb := D.observed_sum p b V β A₀ x hh Z G (1 : Matrix R R (𝓞 K)) 0
    (1 : Matrix L L (𝓞 K)) 0 t N u z (moduli j) y
  rw [Matrix.fromBlocks_one,show Sum.elim (0:R → ℝ) (0:L → ℝ) = 0 from by
    funext i;cases i <;> rfl] at hb
  unfold readAt changeAt
  rw [observed_sum,hb,←add_div]
  congr 1
  ring

#print axioms meanRead_reindex
#print axioms meanRead_sum

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
