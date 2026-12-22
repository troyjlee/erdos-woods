import SelectedNullConstruct

/-!
# Uniform scalar splitting budget at every sufficiently large truncation
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Null Filter

theorem split_budget {D H : ℕ} {B : Book A.Label} {ε : ℝ}
    (C n : ℕ) (t : A.Piece → ℕ)
    (p : Plan B D H) (hL : 2 * A.domain.hi ≤ H) (he : 0 < ε) :
    Splitting r A t B C n D H ε := by
  have hT := cushion_pos E D H
  obtain ⟨K,hK,k,hk,ht⟩ := joint_margins (Class E s) n C hT he
  obtain ⟨a,ha⟩ := stamp_depth (k:=k) C B
  obtain ⟨δ,hd,hε⟩ := ht a
  refine ⟨K,hK,k,hk,?_⟩
  filter_upwards [r.eventually_small s p hd,r.eventually_mixed s p hd,eventually_gt_atTop 0]
    with N hp hh hN
  intro F o m hm d Z hmz hz hd₁ hd₂ hsz V hv S hS Q hQ cuts Y hY
  obtain ⟨l,hl⟩ := hsz
  have L := price_ledger r F S Q Y o hN hL hd hp hh hS hQ hY
  have hn := ha m Z l hl hmz
  subst B
  have ha' : allowance C m = (↑(2*m*C + m:ℕ):ℝ) := by
    unfold allowance spanRate
    push_cast
    ring
  have h₀ : (↑(2*m*C:ℕ):ℝ) ≤ allowance C m := by rw [ha'];gcongr;omega
  have h₁ : (Z:ℝ) ≤ allowance C m := by
    rw [ha']
    exact_mod_cast (show Z ≤ 2*m*C + m by rw [mul_assoc 2]; omega)
  have h₂ : (K:ℝ)*d ≤ allowance C m := by
    rw [ha']
    exact_mod_cast (show K*d ≤ 2*m*C + m by rw [mul_assoc 2]; omega)
  have hl' : A.domain.hi ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hpos : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,mul_zero] at hd₁
    omega
  refine ⟨_,_,?_,?_,V.construct r F S Q Y o hl' hpos L hk hl h₀ h₁ h₂ hn,?_⟩
  · unfold mainRate pureRate; positivity
  · unfold auxRate pureRate; positivity
  · rw [← mul_add,allowance,mul_pow]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hε (sq_nonneg (m:ℝ)))

#print axioms split_budget
end Settings
end ErdosWoods.Comparison.Orders.Radicals
