import SpectralDoubleChange
import OrdersSweepDemand

/-!
# Every marked coordinate on a selected block delivers its jets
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

open Polar

variable [DecidableEq R] (hmesh : V.Clear U)
  (hη : Pitch η) (hpad : 2*s.height*η ≤ ε)
  {y₀ : ℝ} (hy : 0 ≤ y₀) (ht : 3^s.height * y₀ ≤ t)
include hη hpad hy ht

theorem prime_provided (z : ℝ) (ℓ : ℕ) (u N : ℝ) {U₀ : Finset (Fin n)}
    {pick : Fin n → Fin c} {sym : slices p α × R → Fin n → Fin (k+1)}
    (hl : ∀ i a, a ∈ U₀ → (a,pick a,sym i a) ∈ D.itinerary p b r i) (k₀ : m) :
    let X := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    (Z.folded hmesh).Provided (V.demand U₀ pick (Palette.load A sym)) I y₀
      (D.prime p X T z ℓ) (X.waves k₀) := by
  intro X T
  have h₀ : V.rawTest β X.rawSignal (D.itinerary p b r) Z hh t ≤ D.prime p X T z ℓ :=
    (X.retain_markers T ℓ).trans le_self_add
  exact V.provided hη hpad hy ht h₀ X.uses
    (fun i => (X.retain_background T ℓ i).trans le_self_add) hl k₀

theorem current_provided (z : ℝ) (ℓ : ℕ) (u N : ℝ) (k₀ : m) :
    let X := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    (Z.folded hmesh).Provided
      (V.demand {p} (fun _ => b)
        (fun _ I g i => Palette.multiplicity A (symbol ∘ r) I g i.2)) I y₀
      (D.prime p X T z ℓ) (X.waves k₀) := by
  exact D.prime_provided p b V β A₀ x hh Z r hmesh hη hpad hy ht z ℓ u N
    (U₀:={p}) (pick:=fun _ => b) (sym:=fun i _ => symbol (r i.2))
    (by
      intro i a ha
      obtain rfl := mem_singleton.mp ha
      simp [itinerary,Appended,insertAt,fiber,Tensor.peel_here]) k₀

omit hη hpad hy ht in
def previousDemand :=
  V.demand (active n p.val) D.pick (fun l I g (i : slices p α × R) =>
    Palette.multiplicity A symbol I g (insertAt p r i l))

theorem previous_provided (z : ℝ) (ℓ : ℕ) (u N : ℝ) (k₀ : m) :
    let X := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    (Z.folded hmesh).Provided (D.previousDemand p V r) I y₀
      (D.prime p X T z ℓ) (X.waves k₀) := by
  exact D.prime_provided p b V β A₀ x hh Z r hmesh hη hpad hy ht z ℓ u N
    (U₀:=active n p.val) (pick:=D.pick) (sym:=fun i l => symbol (insertAt p r i l))
    (by
      intro i l hl
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨l,by simpa [active] using hl,rfl⟩) k₀

#print axioms current_provided
#print axioms previous_provided

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
