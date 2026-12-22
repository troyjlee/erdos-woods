import OrdersTrack

/-!
# C4 level inequality for physical placements

Independent packets may start at any prior histories and any alphabets.
The common suffix may be one level, all levels, or an intermediate run.
Only the marker lengths without padding enter the normalizing term.
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open Cone WindowPrice
open Filter

variable {N U ℓ ρ η : ℝ} {I : Sector}
  {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]

variable {ν : Type} [Fintype ν]
  (A₀ : Method β m s) (x : α → Source K m dir)
  (p : α → Track n c k) (he : 0 ≤ ε)
  (O : ν → Output.Request K (α × m))


theorem history_append (w u : Track n c k) :
    V.history β (w ++ u) = Book.run (V.path β u) (V.history β w) := by
  rw [history,history,path_append,Book.run_append]

def sources := fun j => Source.run (V.path β (p j)) (x j)

omit [Fintype α] in
theorem sources_append (u : Track n c k) :
    V.sources β x (fun j => p j ++ u) =
      Method.advance (V.path β u) (V.sources β x p) := by
  funext j
  simp only [sources,Method.advance,path_append,Source.run_append]

def histories := fun j => V.history β (p j)

def price (Z : V.Display n c H g) (W : System K) (t N : ℝ) :=
  A₀.fleet (V.sources β x p) V.scheme Z.timeAt he O W (V.histories β p) t N

theorem level_comparison [IsGalois ℚ K] (u : Track n c k) (hu : u.legal)
    (hp : ∀ j, ∀ z ∈ p j, ∀ y ∈ u, z.1 < y.1)
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (h₀ : 0 ≤ ℓ) (ht : 3^s.height * ℓ ≤ t) (hN : t ≤ N) (hρ : 0 < ρ) :
    ∀ᶠ g : ℝ in atTop, ∀ {H : ℝ} (Z : V.Display n c H g)
      {ν : Type} [Fintype ν] (O : ν → Output.Request K (α × m)),
      Method.names O D ℓ → ∀ W : System K,
        V.price β A₀ x p he O Z W t N ≤
          V.price β A₀ x (fun j => p j ++ u) he O Z W t N +
            A₀.debit N (V.path β u) (V.sources β x p) + ρ := by
  filter_upwards [A₀.comparison (V.sources β x p) V.scheme he (V.histories β p)
    h₀ ht hN hρ (V.path_stable β u) (fun _ => V.path_paid β)
    (fun j => V.history_before β (hp j)) (V.path_ordered β hu)] with g hg
  intro H Z ν _ O ho W
  have ha : V.histories β (fun j => p j ++ u) =
      fun j => Book.run (V.path β u) (V.histories β p j) :=
    funext fun j => V.history_append β (p j) u
  rw [price,price,sources_append,ha]
  exact hg Z.timeAt (fun _ _ h => Z.gap _ _ h) (fun _ => V.path_covers β Z he hd hw)
    O ho W

#print axioms level_comparison
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
