import SpectralEquipAuxiliary
import SpectralSettled

/-!
# Balanced readings at each admissible prefix modulus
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
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))


variable (C : Config V symbol penalty H B n (G^2))
    [IsGalois ℚ K] [NeZero ℓ] {τ lower : ℝ}
    (hη : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hz : 0 ≤ z) (hu : z+n*H ≤ u) (ht' : 3^s.height * u ≤ t)
    (hd : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hx : Startup (c:=G^2) β A₀ x V penalty w τ)
    (hpen : ∀ i, penalty i ≤ B)
    (hsp : n*B + log ℓ + max lower 0 ≤ w)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (hg : (G:ℝ)^6 < Real.log (V.clock.site none).resPrime.val)
    (hrdy : ReadyAt (V.clock.site none) (Y.reduce K) ℓ j lower)
    (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (address : L → ι)
    (hp : ∀ b l, (place (b,l)).1 = (p,Sum.inl (b,address l)))
    (hl : ∀ b l, (V.pieceAt (place (b,l)).1).len = lengths l)
    (T : C.AuxiliaryBasis p r' z)

variable [Nonempty (Fin (G^2))]
    (hp₀ : ∀ i, penalty (r' i) = 0)
    (hq : ∀ b l i, req l i = Palette.multiplicity A (symbol ∘ r) (address l) (place (b,l)).2 i)
    (ha : Antitone a) (hr : ∀ i, a i ∈ Set.Icc 0 H)
    (hM : W.det ≠ 0) (hD : ∀ i, (D₀ i).det ≠ 0)

include hmesh ht hp₀ hq hr hM hD
include hη hpad hH hz hu ht' hd hτ hx hpen hsp hj hm hg hrdy blank hp hl T

theorem settled_at :
    C.Settled p V β A₀ x hh Z Sys r W a r' z ℓ lengths req D₁ ha
      (residual K penalty n w ℓ) (Fintype.card R * (finrank ℚ K * (τ+10))) t N u (j:=j) := by
  let b₀ : Fin (G^2) := Classical.arbitrary _
  let J₀ := C.equip p b₀ V β A₀ x hh Z hH r' z ℓ place hmesh lengths hη hpad
    hz hu ht' hd hτ hx hpen hsp hj hm hg hrdy blank address hp hl T (N:=N)
  exact C.settled p V β A₀ x hh Z Sys hH r W a r' z ℓ ht place hmesh lengths req D₁
    b₀ blank ha hr hM hD J₀ (C.fee_filled p b₀ r' V Z hmesh w τ ℓ hp₀)
    (C.current_at p V β A₀ x hh Z hH r z ℓ place hmesh req hη hpad hz hu ht' address hp hq N)

#print axioms settled_at

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
