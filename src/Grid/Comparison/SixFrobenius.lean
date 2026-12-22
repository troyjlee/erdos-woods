module

public import Grid.Comparison.SixShift
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Frobenius on the two split coordinates

Work over an arbitrary commutative ring of characteristic p so that
reduction modulo p can retain nilpotents. The two roots z and v are
mutual inverses. Exchanging z and v covers integral rows at poles.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
variable {R : Type*} [CommRing R]

def splitRow (k : ℕ) (a b z v : R) : R × R :=
  (a+b, a*z^k + b*v^k)

def Slot.markRow (x : Slot) (u z v : R) : R × R :=
  splitRow x.k (u^x.k * x.direct (u^12)) (x.reversed (u^12)) z v

def initialRow (k : ℕ) (u z v : R) : R × R := splitRow k (u^k) 1 z v

theorem split_swap (k : ℕ) (a b z v : R) :
    splitRow k b a z v = splitRow k a b v z := by
  unfold splitRow
  exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem twelfth_reduce {z : R} (hz : z^12 = 1) (n : ℕ) : z^n = z^(n%12) := by
  calc
    _ = z^(n%12 + 12*(n/12)) := congrArg (fun m : ℕ => z^m) (Nat.mod_add_div n 12).symm
    _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]

namespace Shift
variable {w : Shift} {x : Slot} {z v : R}

theorem Valid.congr (h : w.Valid x) : (w.left+x.k) % 12 = w.right % 12 :=
  h.2.2.2.2.2.2.2.1

theorem Valid.comp (h : w.Valid x) : w.compatible x := h.2.2.2.2.2.2.2.2.1

theorem Valid.root (h : w.Valid x) (hz : z^12 = 1) (hv : z*v = 1) :
    z^(w.low*w.q) = if w.swap then v^x.k else z^x.k := by
  have r : z^(w.left+x.k) = z^w.right := by
    rw [twelfth_reduce hz (w.left+x.k), h.congr, ← twelfth_reduce hz w.right]
  cases hs : w.swap
  · simp only [left,right,hs,Bool.false_eq_true,↓reduceIte,zero_add] at r ⊢
    exact r.symm
  simp only [left,right,hs,↓reduceIte,pow_zero,pow_add] at r ⊢
  calc
    _ = z^(w.low*w.q) * (z*v)^x.k := by rw [hv,one_pow,mul_one]
    _ = _ := by rw [mul_pow,← mul_assoc,r,one_mul]

theorem Valid.frobenius [CharP R w.p] (h : w.Valid x) (u : R)
    (hz : z^12 = 1) (hv : v^12 = 1) (hiv : z*v = 1) :
    ∃ m : R,
      (x.markRow u z v).1 = m * (initialRow w.low u z v).1^w.q ∧
      (x.markRow u z v).2 = m * (initialRow w.low u z v).2^w.q := by
  have : Fact w.p.Prime := ⟨h.2.1⟩
  have ha (a b : R) : (a+b)^w.q = a^w.q+b^w.q :=
    add_pow_char_pow a b w.p w.step
  have H := h.comp.identity u
  have lz := h.root hz hiv
  have lv := h.root hv (show v*z = 1 by rw [mul_comm,hiv])
  simp only [Slot.markRow,initialRow,splitRow,ha,mul_pow,one_pow,one_mul,← pow_mul,lz,lv]
  cases hs : w.swap
  · simp only [left,right,hs,Bool.false_eq_true,↓reduceIte,pow_zero,one_mul] at H ⊢
    refine ⟨x.reversed (u^12), ?_, ?_⟩ <;> rw [H] <;> ring
  simp only [left,right,hs,↓reduceIte,pow_zero,one_mul] at H ⊢
  refine ⟨u^x.k * x.direct (u^12), ?_, ?_⟩ <;> rw [← H] <;> ring

theorem Valid.pole [CharP R w.p] (h : w.Valid x) (u : R)
    (hz : z^12 = 1) (hv : v^12 = 1) (hiv : z*v = 1) :
    let high := splitRow x.k (x.reversed (u^12)) (u^x.k * x.direct (u^12)) z v
    let low := splitRow w.low 1 (u^w.low) z v
    ∃ m : R, high.1 = m * low.1^w.q ∧ high.2 = m * low.2^w.q := by
  dsimp only
  rw [split_swap x.k,split_swap w.low]
  exact h.frobenius u hv hz (by rw [mul_comm,hiv])

#print axioms Valid.frobenius
end Shift
end ErdosWoods.Comparison.Four.Spectral
