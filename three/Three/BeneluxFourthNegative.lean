import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative values of the fourth remainder

Put t=−d. Positivity of 4096−ct leaves 34,707 positive pairs.
Test divisibility in the naturals first, then recover b, A+8, s
and finally 8X² by exact integer divisions.
-/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private def rejectsFourth (c t : ℤ) : Bool :=
  let k := 4096-c*t
  let n := (c-32)^4-256*k
  let b := n/(c*k)
  let m := 16*b+512-t
  let a := m/c
  let p := a*b+128-c
  let s := p/16
  let h := a*s-b-24
  n != b*(c*k) || decide (b ≤ 0) || m != a*c || p != s*16 || h != (Int.sqrt (h/8))^2*8

private def testFourth (c t : ℕ) : Bool :=
  ((c-32)+(32-c))^4 % (4096-c*t) != 0 || rejectsFourth c t

private def row (c : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => testFourth c (k+1) && row c k

private def rows : ℕ → Bool
  | 0 => true
  | c+1 => row (c+1) (4095/(c+1)) && rows c

private theorem fourth_table : rows 4095 = true := by decide +kernel

private theorem row_at {c t N : ℕ} (hc : 0<c) (ht : 0<t)
    (le : c*t≤4095) (h : rows N = true) (bound : c≤N) : testFourth c t = true := by
  have hit {n : ℕ} (p : row c n = true) (u : t ≤ n) : testFourth c t = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [row,Bool.and_eq_true] at p
      rcases eq_or_lt_of_le u with eq|lt
      · rw [eq];exact p.1
      exact ih p.2 (by omega)
  induction N with
  | zero => omega
  | succ N ih =>
    rw [rows,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le bound with eq|lt
    · subst c
      exact hit h.1 ((Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm];exact le))
    exact ih h.2 (by omega)

/-- Only the signs of b,c,d and the positive denominator are needed. -/
theorem fourth_negative_of_pos {X A s b c d : ℤ} (bp : 0<b) (cp : 0<c) (dn : d<0)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512)
    (eq : (b*c+256)*(c*d+4096)=(c-32)^4) (pd : 0<c*d+4096) : False := by
  let t := -d
  have tp : 0<t := by unfold t;omega
  have e : 4096-c*t=c*d+4096 := by unfold t;ring
  have le : c.toNat*t.toNat ≤ 4095 := by
    rw [←Int.toNat_mul cp.le tp.le];omega
  have bound : c.toNat ≤ 4095 := by
    exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<t.toNat)) le
  have f := row_at (by omega : 0<c.toNat) (by omega : 0<t.toNat) le fourth_table bound
  have dv : 4096-c*t ∣ (c-32)^4 := by rw [e,←eq];exact dvd_mul_left _ _
  have dnat := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow, show (c-32).natAbs = c.toNat-32+(32-c.toNat) by omega,
    show (4096-c*t).natAbs = 4096-c.toNat*t.toNat by
      rw [←Int.toNat_mul cp.le tp.le];have _pos := mul_pos cp tp;omega] at dnat
  unfold testFourth at f
  rw [Nat.mod_eq_zero_of_dvd dnat,Int.toNat_of_nonneg cp.le,Int.toNat_of_nonneg tp.le] at f
  change rejectsFourth c t = true at f
  have k : (c-32)^4-256*(4096-c*t)=b*(c*(4096-c*t)) := by rw [e,←eq];ring
  have p : 0<c*(4096-c*t) := by rw [e];exact mul_pos cp pd
  have a : 16*b+512-t=(A+8)*c := by unfold t;linarith only [n]
  have q : (A+8)*b+128-c=s*16 := by linarith only [m]
  unfold rejectsFourth at f
  dsimp only at f
  rw [k,Int.mul_ediv_cancel _ p.ne',a,Int.mul_ediv_cancel _ cp.ne',
    q,Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),h,
    Int.mul_ediv_cancel _ (by decide : (8:ℤ)≠0),sq,Int.sqrt_eq,Int.natAbs_sq] at f
  simp [sq,bp.not_ge] at f

-- Retain the height hypotheses in the uniform interface for the fourth step.
set_option linter.unusedVariables false in
theorem fourth_negative {X A s b c d : ℤ} (xp : 1000≤X) (lo : 74≤s) (ap : 800≤A)
    (bp : 0<b) (cp : 0<c) (dn : d<0) (h : (A+8)*s-b-24=X^2*8)
    (m : c=(A+8)*b-16*s+128) (n : d=(A+8)*c-16*b-512)
    (eq : (b*c+256)*(c*d+4096)=(c-32)^4) (pd : 0<c*d+4096) : False :=
  fourth_negative_of_pos bp cp dn h m n eq pd

#print axioms fourth_negative
end ErdosWoods.Three.Benelux.Dividing.Nine
