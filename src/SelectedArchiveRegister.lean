import SelectedArchiveEarlier
import SelectedArchiveShort
/-! # Group by the selected coordinate before taking any model prices -/

set_option autoImplicit false
set_option maxHeartbeats 800000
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

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

abbrev registry : Book (slices p α × R) (V.Index n c) :=
  Book.join (V.histories β (D.itinerary p b r))

def past : Finset (D.registry p b V β r).Index :=
  univ.filter fun i => (D.registry p b V β r).spot i ∈ D.pastCells p V β i.1.1

variable {M₀ : Type} [AddCommMonoid M₀]
    (f : slices p α × R → V.Index n c → M₀)

theorem collected :
    (D.registry p b V β r).collect f =
      ∑ i, ∑ j ∈ D.pastCells p V β i.1 ∪ current p b V (symbol (r i.2)), f i j := by
  rw [registry,Book.collect_join]
  refine sum_congr rfl fun i _ => ?_
  have hi : Function.Injective (V.history β (D.itinerary p b r i)).entry := by
    apply Book.distinct_run (A:=V.scheme)
    · intro j
      exact Empty.elim j
    · exact V.path_ordered β (appended_legal ..)
    · exact fun {x} => Empty.elim x
  have h := Book.sum_entry hi (fun _ => f i)
    (R:=fun _ => D.pastCells p V β i.1 ∪ current p b V (symbol (r i.2)))
    (fun _ j => D.earlier_history p b V β r i j)
  simpa only [Fintype.sum_unique] using! h

theorem sum_past :
    ∑ i ∈ D.past p b V β r, f ((D.registry p b V β r).entry i).1
      ((D.registry p b V β r).spot i) =
      ∑ i, ∑ j ∈ D.pastCells p V β i.1, f i j := by
  let g := fun i j => if j ∈ D.pastCells p V β i.1 then f i j else 0
  have h := D.collected p b V β r g
  rw [past,sum_filter]
  refine h.trans (sum_congr rfl fun i _ => ?_)
  rw [sum_union (D.disjoint_cells p b V β _ _)]
  have hn := D.disjoint_cells p b V β i.1 (symbol (r i.2))
  rw [sum_eq_zero (s:=current p b V (symbol (r i.2)))
    (fun x hx => show g i x = 0 from ite_eq_right (disjoint_right.mp hn hx)), add_zero]
  exact sum_congr rfl fun x hx => ite_eq_left hx

theorem sum_current :
    ∑ i ∈ (D.past p b V β r)ᶜ, f ((D.registry p b V β r).entry i).1
      ((D.registry p b V β r).spot i) =
      ∑ i, ∑ j ∈ current p b V (symbol (r i.2)), f i j := by
  let g := fun i j => if j ∉ D.pastCells p V β i.1 then f i j else 0
  have h := D.collected p b V β r g
  have he : (D.past p b V β r)ᶜ = univ.filter fun i =>
      (D.registry p b V β r).spot i ∉ D.pastCells p V β i.1.1 := by ext; simp [past]
  rw [he,sum_filter]
  refine h.trans (sum_congr rfl fun i _ => ?_)
  have hn := D.disjoint_cells p b V β i.1 (symbol (r i.2))
  rw [sum_union hn,sum_eq_zero (s:=D.pastCells p V β i.1)
    (fun x hx => show g i x = 0 from ite_eq_right (not_not.mpr hx)), zero_add]
  exact sum_congr rfl fun x hx => ite_eq_left (disjoint_right.mp hn hx)

#print axioms sum_past
#print axioms sum_current
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
