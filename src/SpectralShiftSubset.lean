import SpectralWinSubset

/-!
# A uniform increase on a subset and its complement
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

variable [DecidableEq R] [DecidableEq L]
   {s₁ : R → Fin (k+1)} {s₂ : L → Fin (k+1)} {p₁ : R → ℝ} {p₂ : L → ℝ}
   (F₁ : Face M A P s₁ p₁ H B) (F₂ : Face M A P s₂ p₂ H B)
   (hwin : D.Wins p V β A₀ x hh Z G moduli hb hH t N u w z E)


variable {y : ℝ}

def rise (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hy : 0 ≤ y) (hH : y ≤ H) :
    Face M A P symbol penalty H B :=
  { Face.identity hb (hy.trans hH) with
    depth := fun _ => y
    valid := fun _ => ⟨hy,hH⟩
    ordered := fun _ _ _ => le_rfl }

def uniformPrice (K : Type) [Field K] [NumberField K] (penalty : α → ℝ) (y v : ℝ) :=
  ∑ i, y * (v - finrank ℚ K * penalty i)

omit [Nonempty α] in
theorem score_rise (hy : 0 ≤ y) (hy' : y ≤ H) (v : ℝ) :
    (rise (P:=P) hb hy hy').score v = uniformPrice K penalty y v := by
  have hp : (rise (P:=P) hb hy hy').profit = fun i => -(finrank ℚ K * penalty i) :=
    Face.identity_profit (P:=P) hb (hy.trans hy')
  rw [Face.score,uniformPrice,hp]
  simp only [sub_eq_add_neg]
  rfl

omit [DecidableEq α] in
theorem uniformPrice_eq (v : ℝ) : uniformPrice K penalty y v =
    Fintype.card α * (y * (v - finrank ℚ K * 𝔼 i, penalty i)) := by
  have hα : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniformPrice,←Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,Fintype.expect_eq_sum_div_card]
  field_simp

omit [Nonempty α] [DecidableEq R] in
theorem uniformPrice_split (hr : Function.Injective r) (v : ℝ) :
    uniformPrice K penalty y v =
      uniformPrice K (penalty ∘ r) y v +
        uniformPrice K (fun i : rest r => penalty i) y v := by
  unfold uniformPrice
  rw [←(complete r hr).sum_comp (fun i => y * (v - finrank ℚ K * penalty i)),Fintype.sum_sum_type]
  rfl

omit [Nonempty α] [Nonempty J] [Nonempty m] in
theorem shift_split (hr : Function.Injective r) (y : ℝ) :
    D.meanRead p b V β A₀ x hh Z G moduli id t N u z 1 (fun _ => y) =
    D.meanRead p b V β A₀ x hh Z G moduli r t N u z 1 (fun _ => y) +
      D.meanRead p b V β A₀ x hh Z G moduli (fun i : rest r => i.val) t N u z 1 (fun _ => y) := by
  rw [meanRead_reindex (e:=complete r hr),Matrix.submatrix_one_equiv]
  have he := D.meanRead_sum p b V β A₀ x hh Z G moduli (1:Matrix R R (𝓞 K)) (fun _ => y)
    (1:Matrix (rest r) (rest r) (𝓞 K)) (fun _ => y) t N u z (complete r hr)
  rw [Matrix.fromBlocks_one,show Sum.elim (fun _ : R => y) (fun _ : rest r => y) =
    (fun _ => y) from by funext i;cases i <;> rfl] at he
  exact he

#print axioms shift_split

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
