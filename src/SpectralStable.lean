import SpectralSheet
import SpectralTarget

/-!
# Strict short-row stability for the actual sheets

A table of numerical margins works uniformly in the subdivision,
trace, symmetric degree and enlargement of the flag weights. It also
allows a finite enlargement of the set of sampled rational primes.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Discount
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  {s : Size} (A : Layout s) (t : A.Piece → ℕ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u)

theorem sheet_useful (h : 1 ≤ u)
    (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) (large : 28 ≤ log q.b)
    {B : Finset ℕ} (pr : ∀ p ∈ B, Nat.Prime p)
    (sumZ : (∑ p ∈ B, (q.z.factorization p:ℝ)*log p) = log q.z) :
    (r.sheet A t n hu).Useful (points E B) := by
  have small' : 2^36*q.a ≤ q.b := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (show 36 ≤ s.cut by cases s <;> decide))).trans small
  have ht := value_lt hq small
  have big := r.selectedFlags_lower pr sumZ hq small'
  have ht' : 0.01 + 5*log 2 + 3/2*log 3 + 3*(totalMass s:ℝ) < 28*5/6 := by
    linarith only [stability_constant s]
  have strict := strict_margin large big ht'
  have pos := Layout.positive s
  have hc (x : Fin 2 → E) (hx : x ≠ 0) :
      (r.selectedFlags B).part r.z x ≤ (log q.b/12 + log 2)/6 := by
    rw [← Flags.positive_part]
    exact r.part_le _ ht hq.2.1 (signed_ratio hq) (r.selectedFlags_close B hq ht) x hx
  have hm : 0 < (r.sheet A t n hu).mass (r.sheet A t n hu).main := by
    rw [r.sheet_mass]
    exact pos
  refine (r.sheet_realizes A t n hu B).useful hm (zero_lt_one.trans_le h) hc ?_
  rw [r.sheet_mass]
  exact strict.trans_le (le_mul_of_one_le_left (by linarith only [strict,pos]) h)

variable {y : ℕ} {j : Row} (R : Radicals (Row.ratio y j).value E)

theorem row_sheet (hy : Row.Ready y s.cut) (h : 1 ≤ u) {B : Finset ℕ}
    (sub : relevant s y ⊆ B) (pr : ∀ p ∈ B, Nat.Prime p) :
    (R.sheet A t n hu).Useful (points E B) :=
  R.sheet_useful A t n hu h (Row.primitive hy.positive j) (Row.small hy j)
    (Row.tall hy j) pr (log_complement hy.positive j ((support_sub s y).trans sub) pr)

#print axioms row_sheet
end ErdosWoods.Comparison.Orders.Radicals
