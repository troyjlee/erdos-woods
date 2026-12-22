import OrdersD5Friction
import SpectralReadSum

/-! # Monotonicity of extension defects under injective restriction -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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

variable {R : Type} [Fintype R] (r₀ : R → α)

variable [DecidableEq R] {ξ : ℕ}


omit [Nonempty α] [Nonempty m] in
theorem friction_partition {L : Type} [Fintype L] [DecidableEq L]
    (t N u z : ℝ) (ℓ ξ : ℕ) (e : R ⊕ L ≃ α) :
    D.friction p b V β A₀ x hh Z G id t N u z ℓ ξ =
      D.friction p b V β A₀ x hh Z G (fun i => e (.inl i)) t N u z ℓ ξ +
      D.friction p b V β A₀ x hh Z G (fun i => e (.inr i)) t N u z ℓ ξ := by
  have hs (m₀ : ℕ) := D.observed_sum p b V β A₀ x hh Z G (1 : Matrix R R (𝓞 K)) 0
    (1 : Matrix L L (𝓞 K)) 0 t N u z m₀ e
  have hh' (m₀ : ℕ) := D.observed_reindex p b V β A₀ x hh Z G id 1 0 t N u z m₀ e
  simp only [Matrix.fromBlocks_one,show Sum.elim (0:R → ℝ) (0:L → ℝ) = 0 from by
    funext i; cases i <;> rfl] at hs
  simp only [Function.id_comp,Matrix.submatrix_one_equiv,show (0:α → ℝ) ∘ e = 0 from rfl,hs]
    at hh'
  simp only [friction,hh',Fintype.card_prod,←Fintype.card_congr e,
    Fintype.card_sum,Nat.cast_mul,Nat.cast_add]
  ring

omit [Nonempty m] in
theorem friction_le [Profiles] [NeZero ℓ] [NeZero ξ] (hr : Function.Injective r₀)
    (hH : 0 ≤ H) (ht : t ≤ N) (hz : 0 ≤ z) (hu : z+n*H ≤ u) :
    D.friction p b V β A₀ x hh Z G r₀ t N u z ℓ ξ ≤
      D.friction p b V β A₀ x hh Z G id t N u z ℓ ξ := by
  let e := (Equiv.sumCongr (Equiv.ofInjective r₀ hr)
    (Equiv.refl (↥(Set.range r₀)ᶜ))).trans (Equiv.Set.sumCompl (Set.range r₀))
  rw [D.friction_partition p b V β A₀ x hh Z G t N u z ℓ ξ e]
  exact le_add_of_nonneg_right (D.friction_nonneg p b V β A₀ x hh Z G _ hH ht hz hu)

#print axioms friction_le
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
