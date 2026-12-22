import OrdersD5Identity
import SpectralInitialDepth

/-! # Nonnegative shortfall of extending a restricted block at the selected level -/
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


def lengthRate (u z : ℝ) (ξ : ℕ) :=
  (finrank ℚ K:ℝ) * (u - 𝔼 a, D.initial p z a) * log ξ

def friction (t N u z : ℝ) (ℓ ξ : ℕ) :=
  Fintype.card m * I.mass * Fintype.card (slices p α × R) * D.lengthRate p u z ξ -
    (D.observed p b V β A₀ x hh Z G r₀ t N u z (ℓ*ξ) 1 0 -
      D.observed p b V β A₀ x hh Z G r₀ t N u z ℓ 1 0)

omit [Nonempty m] in
theorem friction_nonneg [Profiles] [NeZero ℓ] [NeZero ξ] (hH : 0 ≤ H)
    (ht : t ≤ N) (hz : 0 ≤ z) (hu : z+n*H ≤ u) :
    0 ≤ D.friction p b V β A₀ x hh Z G r₀ t N u z ℓ ξ := by
  obtain ⟨Y,hY⟩ := D.run_inverse p R
  let S : Matrix R R (𝓞 K) := 1
  let T := times V hh Z t N u
  let L := D.batch p b V β A₀ x r₀
  let d := D.runDepth p z (0 : R → ℝ)
  have hd (i : slices p α × R) : d i ≤ T.prefixDepth := by
    change D.initial p z i.1 + 0 ≤ u
    exact le_trans (add_le_add le_rfl hH) (D.initial_range p hH hz hu i.1).2

  have hx := L.prefix_extension T G (D.runMatrix p S) d ℓ ξ hY hd
  have he : I.mass * Fintype.card m * finrank ℚ K * log ξ * ∑ i, (T.prefixDepth - d i) =
      Fintype.card m * I.mass * Fintype.card (slices p α × R) * D.lengthRate p u z ξ := by
    have hc : (Fintype.card (slices p α):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [d,runDepth,Pi.zero_apply,add_zero,show T.prefixDepth = u from rfl,
      Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,lengthRate,
      Fintype.card_prod,Nat.cast_mul,Fintype.expect_eq_sum_div_card]
    rw [←Finset.mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [he] at hx
  rw [friction,observed_eq,observed_eq,PacketBatch.press_eq _ _ _ _ _ _ ht,
    PacketBatch.press_eq _ _ _ _ _ _ ht]
  linarith only [hx]

#print axioms friction_nonneg
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
