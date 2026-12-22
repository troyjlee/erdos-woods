import OrdersD5Slide

/-! # Averaged extension shortfall for a selected subset of letters -/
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

variable {L₀ Δ : ℕ} {S : ℝ} (D₀ : Config V symbol penalty H B n c)
    (f : ℕ → ℕ) [Profiles]

include hb hH in
theorem friction_mean (hr : Function.Injective r₀) (ht : t ≤ N)
    (hz : 0 ≤ z) (hu : z+n*H ≤ u)
    (hξ : 0 < ξ) (hf : ∀ i, 0 < f i) (hstep : ∀ i, f (i+Δ) = f i * ξ)
    (htight : Tight β A₀ x hh Z G (fun i : Fin (L₀+Δ) => f i) symbol penalty H B
      t N u w S) :
    (𝔼 i : Fin L₀, D₀.friction p b V β A₀ x hh Z G r₀ t N u z (f i) ξ) ≤
      (Fintype.card m * I.mass * Fintype.card (Fin n → α)) * (2*S*Δ/L₀) := by
  let C := D₀.push p b (Face.identity hb hH)
  let v i := C.deviation (p.val+1) β A₀ x hh Z G t N u w z (f i)
  have he : ∀ i < L₀+Δ, |v i| ≤ S :=
    fun i h => (htight C (p.val+1) ⟨i,h⟩).1 z hz hu
  have hI := I.mass_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shifted_average v he) (by positivity))
  rw [mul_expect]

  refine expect_le_expect (fun i _ => ?_)
  let : NeZero ξ := ⟨hξ.ne'⟩
  let : NeZero (f i) := ⟨(hf i).ne'⟩
  refine (D₀.friction_le p b V β A₀ x hh Z G r₀ hr hH ht hz hu).trans_eq ?_
  rw [D₀.friction_eq p b V β A₀ x hh Z G hb hH t N u w z (hf i) hξ,←hstep]

#print axioms friction_mean
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
