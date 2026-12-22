import SpectralPrimeSupplies

/-!
# Bounds on the shared starting depths and explicit linear combinations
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
    {m : Type} [Fintype m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar Matrix
variable [DecidableEq R] {X : Type} [Fintype X] [Nonempty X] {E₀ : Env X}
  {y : m → X → (slices p α × R) → 𝓞 K}
  (hy : ∀ k j, E₀.Typed I (fun x => y k x j))

omit [Nonempty X] [Fintype X] [Fintype m] in
theorem signal_sum (i : slices p α) (k₀ : m) (j : R) :
    D.signal p y i k₀ j =
      ∑ b, D.context p i b • (fun x => y k₀ x (b,j)) := by
  funext x
  rw [signal_apply,Finset.sum_apply]
  rfl

include hH in
theorem initial_range (hz : 0 ≤ z) (hu : z+n*H ≤ u) (i : slices p α) :
    0 ≤ D.initial p z i ∧ D.initial p z i + H ≤ u := by
  have hsize : (Fintype.card {l // l ≠ p}:ℝ) = n-1 := by
    have h : Fintype.card {l // l ≠ p} = n - 1 :=
      (Fintype.card_subtype_compl (fun l => l = p)).trans (by simp)
    rw [h,Nat.cast_sub (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) p.isLt)),
      Nat.cast_one]
  unfold initial Tensor.profile Tensor.depth
  constructor
  · exact add_nonneg hz (sum_nonneg fun l _ => (D.legal _ hH l _).1)
  have he := sum_le_sum (s:=univ) (fun l : {l // l ≠ p} => fun _ => (D.legal p.val hH l (i l)).2)
  rw [sum_const,card_univ,nsmul_eq_mul,hsize] at he
  linarith only [he,hu]

#print axioms initial_range

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
