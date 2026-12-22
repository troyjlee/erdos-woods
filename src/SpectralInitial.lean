import SpectralTaps
import OrdersStageSum

/-!
# Setting the initial valuation of a stage

Rational valuations in the completed algebraic closure give an arbitrary
one-sided precision for a common Teichmüller factor.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Relative
open scoped Classical

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {P : Prism p K}

structure Initial (P : Prism p K) where
  phase : Slot p K
  base : P.R
  teich : P.isTeich base
  ne : base ≠ 0

namespace Initial

def price (b : Initial P) := P.w b.phase b.base

theorem rational (P : Prism p K) (i : Slot p K) {q : ℚ} (hq : 0 ≤ q) :
    ∃ b : Initial P, b.price = (q:ℝ) * log p.val := by
  obtain ⟨x,hx⟩ := rational_value p q hq
  let i : Slot p K := (0,i.2)
  let a := P.teich i.1 x
  have hv : P.ev i a = x := P.ev_teich _ i.2 _ (norm_le hx (by exact_mod_cast hq))
  have ha : a ≠ 0 := by
    intro h
    exact hx.ne (hv.symm.trans (by rw [h,map_zero]))
  refine ⟨⟨i,a,P.isTeich_teich ..,ha⟩,?_⟩
  change P.w i a = _
  rw [w_exact (show VExact p.val (P.ev i a) (q:ℝ) by rwa [hv]),discount]
  simp [i]

theorem approximate (P : Prism p K) (i : Slot p K) {x δ : ℝ} (hx : 0 ≤ x)
    (hd : 0 < δ) : ∃ b : Initial P, x - δ ≤ b.price ∧ b.price ≤ x := by
  have hp : 0 < log (p.val:ℝ) := log_pos (by exact_mod_cast p.prop.one_lt)
  rcases hx.eq_or_lt with h|h
  · obtain ⟨b,hb⟩ := rational P i (q:=0) le_rfl
    exact ⟨b,by rw [hb,Rat.cast_zero,zero_mul,← h]; linarith,
      by rw [hb,Rat.cast_zero,zero_mul,← h]⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show max 0 ((x-δ)/log p.val) < x/log p.val from
      max_lt (div_pos h hp) (div_lt_div_of_pos_right (sub_lt_self x hd) hp))
  obtain ⟨h0,h₁⟩ := max_lt_iff.mp hq
  obtain ⟨b,hb⟩ := rational P i (q:=q) (by exact_mod_cast h0.le)
  exact ⟨b,by rw [hb]; exact ((div_lt_iff₀ hp).mp h₁).le,
    by rw [hb]; exact ((lt_div_iff₀ hp).mp hq').le⟩

#print axioms approximate

end Initial
end ErdosWoods.Comparison.Orders.Jet
