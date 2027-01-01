import Match.SmallGapScan
import Match.RepeatedCofactorSound

/-! # Coverage for the prime-power quotient test below the 200-bit cutoff -/

set_option autoImplicit false
set_option exponentiation.threshold 900
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.SmallGap
open RepeatedCofactor

variable {p j s X a n i t : ℕ}

theorem test_sound (sp : 0<s) (big : 1000<X) (ne : (X^2)^2≠p^j)
    (eq : num p j=s*(X^2-1)) (lo : a≤j) (hi : j<a+2^n)
    (check : test p a s n=true) : False := by
  have d : s∣num p j := ⟨_,eq⟩
  induction n generalizing a with
  | zero =>
    have e : Nat.succ (Nat.div (num p j) s)=X^2 := by
      change num p j/s+1=X^2
      rw [eq,Nat.mul_div_cancel_left _ sp]
      have : 0<X^2 := Nat.pow_pos (by omega)
      omega
    have r : Nat.beq (Nat.mod (num p j) s) 0=true :=
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd d)
    have gt := Nat.pow_lt_pow_left big (by decide : 2≠0)
    rw [show a=j by omega,test,r] at check
    simp only [e,candidate_square,Nat.sqrt_eq',Nat.pow_eq,Nat.beq_refl,
      Bool.not_true,Bool.false_or,Bool.or_false,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at check
    exact check.elim gt.not_ge ne
  | succ n ih =>
    have cut := d.trans (num_dvd_product lo hi)
    have r : Nat.beq (Nat.mod (product p a (n+1)) s) 0=true :=
      Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd cut)
    rw [test,r,Bool.not_true,Bool.false_or,Bool.and_eq_true] at check
    rw [pow_succ] at hi
    rcases lt_or_ge j (a+2^n) with h|h
    · exact ih lo h check.1
    exact ih h (by omega) check.2

theorem segment_sound (low : 1155≤s) (high : s<2^23)
    (big : 1000<X) (ne : (X^2)^2≠p^j) (eq : num p j=s*(X^2-1))
    (js : first p≤j) (jt : j≤last p)
    (st : s=2+step p*t) (lo : i≤t) (hi : t<i+2^n)
    (check : segment p i n=true) : False := by
  induction n generalizing i with
  | zero =>
    rw [segment,show i=t by omega] at check
    simp only [Nat.add_eq,Nat.mul_eq,←st,Bool.or_eq_true,Nat.ble_eq] at check
    rcases check with (small|large)|found
    · omega
    · omega
    refine test_sound (by omega) big ne eq js ?_ found
    have := Nat.lt_log2_self (n:=last p-first p)
    unfold depth
    omega
  | succ n ih =>
    rw [segment,Bool.and_eq_true] at check
    rw [pow_succ] at hi
    rcases lt_or_ge t (i+2^n) with h|h
    · exact ih lo h check.1
    exact ih h (by omega) check.2

theorem bounds (pr : p.Prime) (vl : 2^28≤p^j) (vh : p^j<2^423) :
    first p≤j ∧ j≤last p := by
  have lg : 0<p.log2 := by
    by_contra! bad
    have h := Nat.lt_log2_self (n:=p)
    rw [show p.log2=0 by omega] at h
    have := pr.two_le
    omega
  constructor
  · unfold first
    apply Nat.div_le_of_le_mul
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact vl.trans (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
  unfold last
  split
  · subst p
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    exact vh.le.trans (by decide)
  apply (Nat.le_div_iff_mul_le lg).mpr
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [mul_comm j,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.log2_self_le pr.ne_zero) j).trans vh.le

theorem sound (pr : p.Prime) (vl : 2^28≤p^j) (vh : p^j<2^423)
    (low : 1155≤s) (high : s<2^23) (big : 1000<X)
    (ne : (X^2)^2≠p^j) (eq : num p j=s*(X^2-1))
    (delta : step p∣s-2) (check : clear p=true) : False := by
  obtain ⟨js,jt⟩ := bounds pr vl vh
  obtain ⟨t,h⟩ := delta
  rw [clear,ite_eq_left pr] at check
  apply segment_sound low high big ne eq js jt (show s=2+step p*t by omega)
    (Nat.zero_le _) _ check
  have pos : 0<step p := by
    unfold step
    split
    · decide
    exact Nat.pow_pos pr.pos
  have le : t≤(2^23-3)/step p := by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    omega
  rw [Nat.zero_add]
  exact le.trans_lt Nat.lt_log2_self

end ErdosWoods.Three.SmallGap
