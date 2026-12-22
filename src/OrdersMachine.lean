import OrdersRebate
import OrdersBench
import OrdersDelivery
import OrdersFiltration

/-!
# Concrete interface for the filtered tests

The copy index α includes both mixing indices and batch coordinates.
At each copy we retain the independent coordinates (z,y) where z is the
graph difference. The original packet signal is x = z + E y.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open Filtration (Column)
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K]
variable {β γ α X : Type} [Fintype β] [Fintype γ] [Fintype α] [Finite X] [Nonempty X]
variable {A : Env X} {N : β → ℕ} {E : γ → Column N → 𝓞 K}
  {J : β → Type} [∀ j, Fintype (J j)] {q : ℚ} {r₀ : Radicals q K}

/-- Prefix data and primed signals for a block experiment. The additional
tests in `fixed` contain the shadows, floor taps and the unmarked reserve. -/
structure Machine (K : Type) [Field K] (A : Env X) (α γ : Type) {β : Type} (N : β → ℕ) where
  cut : Cut
  signal : α → X → Jet.Inputs K γ (Column N)
  typed (a : α) : A.Typed cut.I (signal a)
  d : α → ℝ
  t : β → ℝ
  U : ℝ
  modulus : ℕ
  prefixDepth : ℝ
  fixed : Test K A
  old : Test K A
  basic : fixed.Taps
  pure : old.Pure

namespace Machine
variable (M : Machine K A α γ N)

abbrev size (N : β → ℕ) (j : α × β) := N j.2

def Y : Family K A (fun j : α × β => Rows (size N j)) where
  cut := M.cut
  signal j x k := (M.signal j.1 x).2 ⟨j.2,k⟩
  typed j := (M.typed j.1).post (fun y k => y.2 ⟨j.2,k⟩)
  depth j := M.d j.1 + M.t j.2

def difference (a : α) (i : γ) : Tap K A :=
  ⟨M.cut,fun x => (M.signal a x).1 i,(M.typed a).post (fun y => y.1 i),0⟩

def common : Test K A :=
  M.fixed + ∑ a, (Jet.extra (c:=M.cut) (M.typed a) M.modulus M.prefixDepth +
    Jet.extra (c:=M.cut) (M.typed a) 0 (M.d a) +
      ∑ i, Test.tap (M.difference a i) (M.d a + M.U))

def T : Test K A := M.common + M.old

def original (E : γ → Column N → 𝓞 K) (a : α) (i : γ) (x : X) :=
  Jet.joined E (M.signal a x) i

def Served (E : γ → Column N → 𝓞 K) {κ : ℝ} (hk : 0 < κ)
    (τ : Gal(K/ℚ)) (D : Band) (k : γ → ℕ) :=
  ∀ a i, ∀ l ≤ k i, M.original E a i ∈ deliveries M.T M.cut.J κ τ (D.scale κ hk) l (M.d a + M.U)

def Routed (r₀ : Radicals q K) (R : ∀ j, Sheet K (J j)) {κ : ℝ} (hk : 0 < κ) (δ : ℝ) :=
  ∀ j : α × β, ∀ p ∈ (R j.2).poles r₀ (N j.2),
    0 < p.order → M.Y.Routed (j:=j) M.T hk δ p

omit [NumberField K] [Fintype γ] [Fintype α] [Finite X] [Nonempty X] in
theorem typed_original (E : γ → Column N → 𝓞 K) (a : α) :
    A.Typed M.cut.I (fun x i => M.original E a i x) :=
  (M.typed a).post fun x => Jet.joined E x

omit [NumberField K] [Finite X] [Nonempty X] in
theorem taps : M.common.Taps := by
  simp [common,Jet.extra,Test.Taps,M.basic]

omit [NumberField K] [Finite X] [Nonempty X] in
theorem pure_T : M.T.Pure := by
  rw [T,Test.Pure,Test.all_add]
  exact ⟨M.taps.pure,M.pure⟩

def bench (r₀ : Radicals q K) (R : ∀ j, Sheet K (J j)) {κ : ℝ} (hk : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) (hr : M.Routed r₀ R hk δ)
    (hd : ∀ a j, 0 ≤ M.d a + M.t j)
    {small remote : Finset (FinPlace K)}
    (h : Disjoint small remote) (ha : Active N R small)
    (hq : ∀ v ∈ remote, ∀ j, (R j).basis v = 1 ∧ (R j).shift v = 0) :
    Bench r₀ A (size (α:=α) N) (fun j => J j.2) where
  small := small
  remote := remote
  separate := h
  κ := κ
  pos := hk
  Y := M.Y
  R j := R j.2
  active j := ha j.2
  quiet v hv j := hq v hv j.2
  nonneg j := hd j.1 j.2
  T := M.T
  pure := M.pure_T
  δ := δ
  gap := hδ
  route := hr

#print axioms bench
end Machine
end ErdosWoods.Comparison.Orders.Discount
