import SpectralInitialDepth
import SpectralMeasuredAt

/-!
# The current slot supplies the transformed readings for every candidate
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

variable {n G h : ℕ} {a : Fin n} {pick : Fin n → Fin (G^2)}
    {row : Fin n → α} {d : Fin (G^2)}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n (G^2))
    (h : ℕ) (p : Fin n) (b : Fin (G^2)) (F : Face M A P symbol penalty H B)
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
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ)
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))


variable (hη : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hz : 0 ≤ z) (hu : z+n*H ≤ u) (ht' : 3^s.height * u ≤ t)
include hη hpad hz hH hu ht'

omit [Fintype L] in
theorem current_at (address : L → ι)
    (hp : ∀ b l, (place (b,l)).1 = (p,Sum.inl (b,address l)))
    (hq : ∀ b l i, req l i = Palette.multiplicity A (symbol ∘ r) (address l) (place (b,l)).2 i)
    (N : ℝ) :
    D.CurrentAt p V β A₀ x hh Z r z ℓ place hmesh req t N u := by
  intro b X κ hk a k₀ l i j hj hj'
  have hd := D.initial_range p hH hz hu a
  have ht'' := (mul_le_mul_of_nonneg_left hd.2 (show (0:ℝ) ≤ 3^s.height by positivity)).trans ht'
  have he := D.current_provided p b V β A₀ x hh Z r hmesh hη hpad
    (add_nonneg hd.1 hH) ht'' z ℓ u N k₀
  rw [signal_sum]
  apply Submodule.sum_mem
  intro a' _
  apply Submodule.smul_mem
  apply he κ hk (place (b,l)).1 (place (b,l)).2 (a',i) j hj
  rw [hq b] at hj'
  simpa [demand,hp] using hj'

#print axioms current_at

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
