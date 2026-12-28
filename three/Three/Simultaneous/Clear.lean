import Three.Simultaneous.Reserve
import Mathlib.Data.Nat.Choose.Sum

/-! # Removing the extra powers of the denominator by a binomial identity -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

namespace Pieces
variable {E : Tests R} {s T B F : R} {g m : ℕ}

private theorem large (hs : E.deg.le 10 s) (ht : E.deg.le p T)
    (budget : Pieces E ((b+10*j)*p) (g*p) (s^(j*p)*F)) (good : Pieces E (11*p) p B)
    (lo : j ≤ i) (up : i ≤ m) :
    Pieces E ((b+11*m)*p) (g*p) (F*((s^p*T)^i * B^(m-i) * (m.choose i:R))) := by
  have a : E.deg.le (11*p) (s^p*T) := E.deg.mono (E.deg.mul (E.deg.pow hs p) ht) (by omega)
  have e : F*((s^p*T)^i * B^(m-i) * (m.choose i:R)) =
      s^(j*p)*F * T^j * (s^p*T)^(i-j) * B^(m-i) * (m.choose i:R) := by
    rw [Nat.mul_comm j p,pow_mul,show (s^p*T)^i = (s^p*T)^j * (s^p*T)^(i-j) from
      by rw [← pow_add,Nat.add_sub_of_le lo],mul_pow (s^p) T j]
    ring
  rw [e]
  have w := (((budget.mul (small (E:=E) (E.deg.pow ht j))).mul
    (small (E:=E) (E.deg.pow a (i-j)))).mul (good.pow (m-i))).mul
    (small (E:=E) (E.deg.nat (m.choose i)))
  apply w.mono _ (by omega)
  rw [Nat.add_zero,← Nat.mul_assoc (i-j),
    ← Nat.mul_assoc (m-i),← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem few (hs : E.deg.le 10 s) (ht : E.deg.le p T)
    (hf : E.deg.le (b*p) F) (good : Pieces E (11*p) p B)
    (lo : g ≤ m-i) (up : i ≤ m) :
    Pieces E ((b+11*m)*p) (g*p) (F*((s^p*T)^i * B^(m-i) * (m.choose i:R))) := by
  have a : E.deg.le (11*p) (s^p*T) := E.deg.mono (E.deg.mul (E.deg.pow hs p) ht) (by omega)
  have w := (small (E:=E) hf).mul
    (((small (E:=E) (E.deg.pow a i)).mul (good.pow (m-i))).mul
      (small (E:=E) (E.deg.nat (m.choose i))))
  refine w.mono ?_ (by simpa only [zero_add,add_zero] using Nat.mul_le_mul_right p lo)
  rw [Nat.add_zero,← Nat.add_mul i, Nat.add_sub_of_le up,Nat.mul_left_comm m 11,
    Nat.add_mul b,Nat.mul_assoc]

/-- It suffices to expand the power j+g-1. Each term supplies either
the missing denominator or at least g units of order on its own. -/
theorem remove (hs : E.deg.le 10 s) (ht : E.deg.le p T)
    (hf : E.deg.le (b*p) F) (budget : Pieces E ((b+10*j)*p) (g*p) (s^(j*p)*F))
    (good : Pieces E (11*p) p B) (identity : s^p*T + B = 1) :
    Pieces E ((b+11*(j+g-1))*p) (g*p) F := by
  let m := j+g-1
  have e : F = F*(s^p*T+B)^m := by rw [identity,one_pow,mul_one]
  rw [e,add_pow,mul_sum]
  apply sum
  intro i hi
  have u : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  rcases le_or_gt j i with h|h
  · exact large hs ht budget good h u
  exact few hs ht hf good (by omega) u

/-- The clearing identity removes ten ordinary powers per step. We
round the gap 129678967 up to 10·12967897 by inserting three more powers. -/
theorem remove_fixed (hs : E.deg.le 1 s) (ht : E.deg.le p T)
    (hf : E.deg.le (75339933*p) F)
    (budget : Pieces E (205018900*p) (999999*p) (s^(129678967*p)*F))
    (good : Pieces E (11*p) p B) (identity : (s^10)^p*T + B = 1) :
    Pieces E (228986778*p) (999999*p) F := by
  refine remove (b:=75339933) (j:=12967897) (g:=999999) (E.deg.mono (E.deg.pow hs 10) (by omega))
    ht hf ?_ good identity
  rw [←pow_mul, ←Nat.mul_assoc, show 10*12967897=3+129678967 by decide,Nat.add_mul 3 129678967,pow_add,mul_assoc (s^(3*p))]
  exact ((small (E:=E) (E.deg.pow hs (3*p))).mul budget).mono (by omega) (by omega)

end Pieces
#print axioms Pieces.remove_fixed
end ErdosWoods.Three.Simultaneous
