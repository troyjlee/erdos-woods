import RelativeOrdinary
import Grid.Comparison.SixShared

/-!
# Shared inputs on the coefficient prism

Convert each checked shift into a relation between the actual branches.
This yields a congruence modulo the whole prime and, at positive weight,
a lower bound for the improved first coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open ErdosWoods.Comparison.Four.Spectral
variable {p : Nat.Primes} {x : Slot} {w : Shift}

theorem aligned (h : w.Valid x) (hp : w.p = p.val)
    {b c : Bool} (hb : x.k = power b) (hc : w.low = power c) :
    (p.val^w.step%12=1 ∨ p.val^w.step%12=11) ↔ b=c := by
  have hl := h.congr
  have hp' : 3 < p.val := by have := h.1; omega
  have hq := pow_residue hp' w.step
  unfold Shift.left Shift.right Shift.q at hl
  rw [hb,hc,hp] at hl
  generalize p.val^w.step = q at *
  cases b <;> cases c <;> cases e : w.swap <;>
    simp only [e,power,Bool.false_eq_true,↓reduceIte,zero_add] at hl ⊢
  all_goals try rw [Nat.add_mod] at hl
  all_goals rw [Nat.mul_mod] at hl
  all_goals rcases hq with hq|hq|hq|hq <;> rw [hq] at hl ⊢ <;> first | decide | contradiction

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)
  (P : Prism p r.coeff) (ι : E →+* ℂ_[p]) (s : ℕ)
  {b c : Bool}

theorem share (h : w.Valid x) (hp : w.p = p.val)
    (hb : x.k = power b) (hc : w.low = power c) (a : P.R) :
    red p (integral P (s+w.step,r.branch ι b) a) =
      red p (integral P (s,r.branch ι c) a)^w.q := by
  unfold Shift.q
  rw [hp]
  exact congruence r P ι s w.step b c h.2.2.1 (by have := h.1; omega) (aligned h hp hb hc) a

theorem share_bound (h : w.Valid x) (hp : w.p = p.val)
    (hb : x.k = power b) (hc : w.low = power c) (a : P.R) {d : ℝ}
    (lo : VBound p.val (P.ev (s,r.branch ι c) a) d) :
    VBound p.val (P.ev (s+w.step,r.branch ι b) a) (min 1 (w.q*d)) := by
  have hs := share r P ι s h hp hb hc a
  rw [← map_pow,red_eq,exact_prime] at hs
  have hm : VBound p.val (P.ev (s+w.step,r.branch ι b) a -
      (P.ev (s,r.branch ι c) a)^w.q) 1 := hs
  simpa only [sub_add_cancel] using
    (hm.mono (min_le_left 1 (w.q*d))).add ((lo.pow w.q).mono (min_le_right _ _))

#print axioms share_bound
end ErdosWoods.Comparison.Orders.Relative
