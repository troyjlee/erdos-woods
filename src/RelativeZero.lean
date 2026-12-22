import RelativeShared

/-!
# One unit of shared gain at zero flag weight

This uses integral inputs in the same coefficient prism, even when the
shift exchanges the two branches. The variables z and v can be reversed
throughout, so the result includes the integral orientation at a pole.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open ErdosWoods.Comparison.Four.Spectral

def applyRow {R : Type*} [CommRing R] (r : R × R) (a b : R) := r.1*a + r.2*b

section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_initial (d : ℕ) (u z v a b : R) :
    f (applyRow (initialRow d u z v) a b) =
      applyRow (initialRow d (f u) (f z) (f v)) (f a) (f b) := by
  simp only [initialRow,applyRow,splitRow,map_add,map_mul,map_pow,map_one]

theorem map_mark (x : Slot) (u z v a b : R) :
    f (applyRow (x.markRow u z v) a b) =
      applyRow (x.markRow (f u) (f z) (f v)) (f a) (f b) := by
  simp only [Slot.markRow,applyRow,splitRow,Slot.direct,Slot.reversed,Slot.evaluate,
    map_sum,map_pow,map_mul,map_add,map_natCast]

end

variable {p : Nat.Primes} {x : Slot} {w : Shift}

theorem vanishing (h : w.Valid x) (hp : w.p = p.val)
    {u z v a d : ModP p} (hz : z^12=1) (hv : v^12=1) (hiv : z*v=1)
    (low : applyRow (initialRow w.low u z v) a d = 0) :
    applyRow (x.markRow u z v) (a^w.q) (d^w.q) = 0 := by
  have : CharP (ModP p) w.p := hp.symm ▸ (inferInstance : CharP (ModP p) p.val)
  have : Fact w.p.Prime := ⟨h.2.1⟩
  obtain ⟨m,ma,mb⟩ := h.frobenius u hz hv hiv
  have hq : 0 < w.q := pow_pos h.2.1.pos _
  have H := congrArg (fun y => m * y^w.q) low
  unfold applyRow at H ⊢
  rw [zero_pow hq.ne',mul_zero,show w.q = w.p^w.step from rfl,
    add_pow_char_pow,mul_pow,mul_pow,mul_add,← mul_assoc,← mul_assoc] at H
  rw [ma,mb]
  exact H

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)
  (P : Prism p r.coeff) (ι : E →+* ℂ_[p]) (s : ℕ) {b c : Bool}

theorem zero_integral (h : w.Valid x) (hp : w.p = p.val)
    (hb : x.k = power b) (hc : w.low = power c) (a d : P.R)
    {u z v : OC p} (hz : z^12=1) (hv : v^12=1) (hiv : z*v=1)
    (low : applyRow (initialRow w.low u z v)
      (integral P (s,r.branch ι c) a) (integral P (s,r.branch ι c) d) = 0) :
    red p (applyRow (x.markRow u z v) (integral P (s+w.step,r.branch ι b) a)
      (integral P (s+w.step,r.branch ι b) d)) = 0 := by
  rw [map_mark,share r P ι s h hp hb hc a,share r P ι s h hp hb hc d]
  apply vanishing h hp
  · rw [← map_pow,hz,map_one]
  · rw [← map_pow,hv,map_one]
  · rw [← map_mul,hiv,map_one]
  rw [← map_initial,low,map_zero]

theorem zero_weight (h : w.Valid x) (hp : w.p = p.val)
    (hb : x.k = power b) (hc : w.low = power c) (a d : P.R)
    {u z v : OC p} (hz : z^12=1) (hv : v^12=1) (hiv : z*v=1)
    (low : applyRow (initialRow w.low (u:ℂ_[p]) z v)
      (P.ev (s,r.branch ι c) a) (P.ev (s,r.branch ι c) d) = 0) :
    VBound p.val (applyRow (x.markRow (u:ℂ_[p]) z v)
      (P.ev (s+w.step,r.branch ι b) a) (P.ev (s+w.step,r.branch ι b) d)) 1 := by
  let f : OC p →+* ℂ_[p] := (OAI.NumberTheory.Transcendence.Arith.Local.integers _).subtype
  have H : applyRow (initialRow w.low u z v)
      (integral P (s,r.branch ι c) a) (integral P (s,r.branch ι c) d) = 0 := by
    apply Subtype.ext
    change f (applyRow (initialRow w.low u z v) (integral P (s,r.branch ι c) a)
      (integral P (s,r.branch ι c) d)) = f 0
    rw [map_initial,map_zero]
    exact low
  have hh := (red_iff _).mp (zero_integral r P ι s h hp hb hc a d hz hv hiv H)
  rw [← show ∀ y : OC p, f y = (y:ℂ_[p]) from fun _ => rfl,map_mark] at hh
  exact hh

#print axioms zero_weight
end ErdosWoods.Comparison.Orders.Relative
