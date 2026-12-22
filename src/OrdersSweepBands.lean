import OrdersJets
import OAI.NumberTheory.Beal.JetBounds.Tile

/-!
# Packing disjoint shifted bands into one period

We retain the gaps as a single measurable piece of shift zero. This lets
the low-energy comparison use the whole residue tap, including the gaps.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]


structure Bands (p : Nat.Primes) (A : Type) where
  base : Band
  period : Period p base
  band : A → Band
  under : ∀ a, band a ≤ base
  apart : ∀ a c, a ≠ c → Disjoint (band a : Set ℝ) (band c : Set ℝ)
  shift : A → ℕ

namespace Bands
variable (B : Bands p A)

def piece : Option A → Set ℝ
  | none => (⋃ a, (B.band a : Set ℝ))ᶜ
  | some a => B.band a

def offset : Option A → ℕ
  | none => 0
  | some a => B.shift a

theorem measurable (a) : MeasurableSet (B.piece a) := by
  cases a with
  | none => exact (MeasurableSet.iUnion fun a => (B.band a).measurableSet).compl
  | some a => exact (B.band a).measurableSet

omit [Fintype A] in
theorem cover (r) : ∃ a, r ∈ B.piece a := by
  by_cases h : ∃ a, r ∈ (B.band a : Set ℝ)
  · obtain ⟨a,ha⟩ := h
    exact ⟨some a,ha⟩
  · exact ⟨none,fun hr => h (Set.mem_iUnion.mp hr)⟩

omit [Fintype A] in
theorem unique {r} {a c} (ha : r ∈ B.piece a) (hc : r ∈ B.piece c) : a = c := by
  cases a <;> cases c
  · rfl
  · exact False.elim (ha (Set.mem_iUnion.mpr ⟨_,hc⟩))
  · exact False.elim (hc (Set.mem_iUnion.mpr ⟨_,ha⟩))
  · exact congrArg some (by
      by_contra hn
      exact Set.disjoint_left.mp (B.apart _ _ hn) ha hc)

def slice (a : Option A) (g : Strip b) : Strip b :=
  g.lower ((B.piece a).indicator g) (g.measurable.indicator (B.measurable a))
    (fun r _ => by
      by_cases h : r ∈ B.piece a
      · rw [Set.indicator_of_mem h]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => by simp [Set.indicator,g.off hr])

theorem slice_here {r a} (hr : r ∈ B.piece a) (g : Strip b) :
    B.slice a g r = g r := Set.indicator_of_mem hr _

theorem slice_away {r a} (hr : r ∉ B.piece a) (g : Strip b) :
    B.slice a g r = 0 := Set.indicator_of_notMem hr _

theorem slice_le (a) (g : Strip b) : B.slice a g ≤ g := by
  intro r
  by_cases h : r ∈ B.piece a
  · exact (B.slice_here h g).le
  · exact (B.slice_away h g).trans_le (g.nonneg _)

theorem all_slices (g : Strip b) :
    univ.sup (fun a => B.slice a g) = g := by
  refine le_antisymm (Finset.sup_le (fun _ _ => B.slice_le _ _)) ?_
  intro r
  obtain ⟨a,ha⟩ := B.cover r
  rw [← B.slice_here ha g]
  exact le_sup (f:=fun a => B.slice a g) (mem_univ a) r

theorem chord {f g k : Strip b} {t : ℝ} (a) (h : Strip.Chord t f g k) :
    Strip.Chord t (B.slice a f) (B.slice a g) (B.slice a k) := by
  refine ⟨h.1,fun r hr => ?_⟩
  by_cases e : r ∈ B.piece a
  · simp only [B.slice_here e,h.2 r hr]
  · simp [B.slice_away e]

#print axioms all_slices
end Bands
end ErdosWoods.Comparison.Orders.Tree.Sweep
