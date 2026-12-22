import SpectralRates

/-!
# Every actual input and residual satisfies the profile restrictions

A zero bound on the indicator of a violation excludes every bad
packet. Testing both signs of the constant functional gives the
exact cardinalities.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)

variable {I : Type} [Fintype I]

def Tested (p : (X → ℕ) → Prop) (q : X → I → ℕ) (m : ℝ) :=
  ∀ (c : (X → ℕ) → ℝ) (v : ℝ), (∀ a, p a → c a ≤ v) → tally q c ≤ m*v

theorem Tested.all {q : X → I → ℕ} {m : ℝ} {p : (X → ℕ) → Prop}
    (h : Tested p q m) (i : I) : p (fun x => q x i) := by
  let c (a : X → ℕ) := if p a then (0:ℝ) else 1
  have hu := h c 0 (by intro a ha; simp [c,ha])
  have hl : c (fun x => q x i) ≤ tally q c :=
    single_le_sum (f:=fun i => c (fun x => q x i))
      (by intro j _; unfold c; split <;> simp) (mem_univ i)
  by_contra hn
  exact (zero_lt_one (α:=ℝ)).not_ge (by simpa [c,hn] using hl.trans hu)

theorem Tested.size {q : X → I → ℕ} {m : ℝ} {p : (X → ℕ) → Prop}
    (h : Tested p q m) : (Fintype.card I : ℝ) = m := by
  apply le_antisymm
  · simpa [tally] using h (fun _ => 1) 1 (fun _ _ => le_rfl)
  · simpa [tally,nsmul_eq_mul] using h (fun _ => -1) (-1) (fun _ _ => le_rfl)

variable (E) [Fintype ι]

theorem inputs :
    Tested P.Offered (R.produce E).input ((4*(K:ℝ)+3)*Fintype.card ι) ∧
    Tested P.Offered (R.absorb E).input ((2*(K:ℝ))*Fintype.card ι) := by
  constructor
  · intro c v h
    rw [mul_assoc]
    exact R.produce_packets E h
  · intro c v h
    rw [mul_assoc]
    exact R.absorb_packets E h

theorem outputs :
    Tested P.Pairable (R.produce E).output ((4*(K:ℝ)+2)*Fintype.card ι) ∧
    Tested P.Pairable (R.absorb E).output ((2*(K:ℝ)+1)*Fintype.card ι) := by
  constructor
  · intro c v h
    rw [mul_assoc]
    exact R.produce_residues E h
  · intro c v h
    rw [mul_assoc]
    exact R.absorb_residues E h

#print axioms inputs
#print axioms outputs
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
