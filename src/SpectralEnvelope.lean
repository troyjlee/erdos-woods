import SpectralSourceBound

/-!
# The only input and residual profiles used by a scalar operation

Each packet is a common baseline, a monotone extension and a
possible core indicator with coefficient Z. Each residue has a
core error bounded by d instead. This statement applies to every
real test function on profiles, including indicators of predicates.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

theorem tally_le {α : Type} [Fintype α] (a : X → α → ℕ) (c : (X → ℕ) → ℝ)
    {b : ℝ} (h : ∀ i, c (fun x => a x i) ≤ b) :
    tally a c ≤ Fintype.card α * b := by
  simpa [tally] using (sum_le_sum (s:=univ) (fun i _ => h i))

namespace Extension
variable {P : Extension X Y ι K d Z}

def Offered (P : Extension X Y ι K d Z) (a : X → ℕ) :=
  ∃ (f : Y → ι → ℕ) (i : ι) (S : X → Prop), (∀ y k, f y k ≤ 2*Z) ∧
    ∀ x, a x = P.base x + P.D f x i + if x ∈ P.core ∧ S x then Z else 0

def Residual (P : Extension X Y ι K d Z) (a : X → ℕ) :=
  ∃ (f : Y → ι → ℕ) (i : ι) (e : X → ℕ), (∀ y k, f y k ≤ 2*Z) ∧
    (∀ x, e x ≤ d) ∧ (∀ x ∉ P.core, e x = 0) ∧
    ∀ x, a x = P.base x + P.D f x i + e x

namespace Demand
variable (U : P.Demand)

theorem offered (j : ℕ) (i : ι) : P.Offered (fun x => U.trail.packet j x i) := by
  refine ⟨U.pathAt (j+1),i,fun _ => False,fun y k => (U.path_limits _ y k).2,fun x => ?_⟩
  simp [Trail.packet,Trail.model,trail]

theorem residual (j : ℕ) (i : ι) : P.Residual (fun x => U.trail.residue j x i) := by
  refine ⟨U.pathAt (j+1),i,fun x => U.trail.decrement j x i,
    fun y k => (U.path_limits _ y k).2,fun _ => U.trail.decrement_le _ _,
    fun _ hx => U.trail.exact_outside _ _ hx,fun _ => U.trail.residue_eq _ _⟩

theorem last (i : ι) : P.Residual (fun x => U.trail.held (2*K) x i) := by
  refine ⟨U.B,i,fun _ => 0,fun y k => (U.below y k).trans
    ((U.between y k).trans (U.cap y k)),fun _ => Nat.zero_le _,fun _ _ => rfl,?_⟩
  intro x
  dsimp only
  rw [U.terminal,add_zero]

end Demand

namespace Request
variable (R : P.Request)

theorem offered_full (i : ι) : P.Offered (fun x => full (P:=P) x i) := by
  refine ⟨0,i,fun _ => True,fun _ _ => Nat.zero_le _,fun x => ?_⟩
  simp [full,P.zero]

theorem offered_high (i : ι) : P.Offered (fun x => R.high x i) := by
  refine ⟨R.H,i,fun _ => False,R.main.cap,fun x => ?_⟩
  simp [high]

theorem offered_marked (i : ι) : P.Offered (fun x => R.marked x i) :=
  ⟨R.L,i,fun x => R.tag x i,fun y k => (R.between y k).trans (R.main.cap _ _),fun _ => rfl⟩

end Request
end Extension
end ErdosWoods.Comparison.Orders.Filtration
