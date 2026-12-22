import OrdersC5

/-!
# A common shift at the selected level, from the lower secant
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
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

omit [Nonempty m] in
theorem cost_shift (t N u w z a : ℝ) (ℓ : ℕ) :
    D.cost h V β A₀ x hh Z G t N u (z+a) ℓ - D.cost h V β A₀ x hh Z G t N u z ℓ =
      D.deviation h β A₀ x hh Z G t N u w (z+a) ℓ - D.deviation h β A₀ x hh Z G t N u w z ℓ +
        a * (residual K penalty n w ℓ - finrank ℚ K * 𝔼 i, penalty i) := by
  have ht : density (D.rate h w ℓ) (D.depth h (z+a)) =
      density (D.rate h w ℓ) (D.depth h z) + a * 𝔼 i, D.rate h w ℓ i := by
    unfold density
    rw [Finset.mul_expect,←expect_add_distrib]
    apply expect_congr rfl
    intro i _
    simp only [depth,Tensor.profile]
    ring
  rw [D.rate_mean] at ht
  unfold cost deviation discrepancy residual
  linarith only [ht]

variable {V} {S : ℝ} (htight : Tight β A₀ x hh Z G moduli symbol penalty H B t N u w S)
    (C : Config V symbol penalty H B n c)
include htight

omit [Nonempty m] [Fintype J] [Nonempty J] in
theorem Tight.shift {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ ρ) (hr : 0 < ρ)
    (hz : ρ ≤ z) (hu : z+a+ρ+n*H ≤ u) (i : J) :
    a * (residual K penalty n w (moduli i) - finrank ℚ K * 𝔼 j, penalty j) - 2*S*a/ρ ≤
      C.cost h V β A₀ x hh Z G t N u (z+a) (moduli i) -
        C.cost h V β A₀ x hh Z G t N u z (moduli i) := by
  have hab : |z-(z+a)| = a := by rw [show z-(z+a) = -a by ring,abs_neg,abs_of_nonneg ha]
  have he := (htight C h i).2 (z+a) z ρ hr (by linarith only [hz,ha]) hu (hab.le.trans ha')
  rw [hab] at he
  rw [cost_shift _ _ _ _ _ _ _ _ _ _ _ _ w]
  linarith only [he]

#print axioms Tight.shift

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
