import Match.RepeatedCofactorScan

/-! # Coverage of the multiplier search -/
set_option autoImplicit false
set_option exponentiation.threshold 700
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.RepeatedCofactor

theorem candidate_square (X : ℕ) : candidate (X^2)=true := by
  have test {r mask : ℕ} (rp : 0<r)
      (h : (List.range r).all (fun i => Nat.testBit mask (i^2%r))=true) :
      Nat.testBit mask (X^2%r)=true := by
    rw [Nat.pow_mod]
    exact List.all_eq_true.mp h (X%r) (List.mem_range.mpr (Nat.mod_lt _ rp))
  simp only [candidate,Bool.and_eq_true]
  repeat' constructor
  all_goals exact test (by decide) (by decide +kernel)

variable {p j s a i n t X : ℕ}

theorem num_dvd_product (lo : a≤j) (hi : j<a+2^n) :
    num p j∣product p a n := by
  induction n generalizing a with
  | zero =>
    rw [product,show j=a by omega]
  | succ n ih =>
    rw [product]
    rw [pow_succ] at hi
    rcases lt_or_ge j (a+2^n) with h|h
    · exact dvd_mul_of_dvd_left (ih lo h) _
    exact dvd_mul_of_dvd_right (ih h (by omega)) _

theorem screen_sound (sp : 0<s) (big : 2^400≤X^2)
    (eq : num p j = s*(X^2-1)) (lo : a≤j) (hi : j<a+2^n)
    (check : screen p a s n=true) : False := by
  have d : s∣num p j := ⟨_,eq⟩
  induction n generalizing a with
  | zero =>
    have e : num p j/s+1=X^2 := by
      rw [eq,Nat.mul_div_cancel_left _ sp]
      omega
    rw [show a=j by omega,screen,ite_eq_left (Nat.mod_eq_zero_of_dvd d)] at check
    simp only [e,candidate_square,ite_true,ite_eq_right (not_lt_of_ge big),Nat.sqrt_eq',
      bne_self_eq_false] at check
    contradiction
  | succ n ih =>
    have cut := d.trans (num_dvd_product lo hi)
    rw [screen,ite_eq_left (Nat.mod_eq_zero_of_dvd cut),Bool.and_eq_true] at check
    rw [pow_succ] at hi
    rcases lt_or_ge j (a+2^n) with h|h
    · exact ih lo h check.1
    exact ih h (by omega) check.2

theorem cells_sound (low : 1155≤s) (high : s<2^18)
    (big : 2^400≤X^2) (eq : num p j = s*(X^2-1))
    (js : start p≤j) (jt : j≤stop p)
    (st : s=2+stride p*t) (lo : i≤t) (hi : t<i+2^n)
    (check : cells p i n=true) : False := by
  induction n generalizing i with
  | zero =>
    rw [cells,show i=t by omega,←st,ite_eq_right (by omega)] at check
    refine screen_sound (by omega) big eq js ?_ check
    have := Nat.lt_log2_self (n:=stop p-start p)
    unfold height
    omega
  | succ n ih =>
    rw [cells,Bool.and_eq_true] at check
    rw [pow_succ] at hi
    rcases lt_or_ge t (i+2^n) with h|h
    · exact ih lo h check.1
    exact ih h (by omega) check.2

theorem exponent_range (pr : p.Prime) (vl : 2^400≤p^j) (vh : p^j<2^640) :
    start p≤j ∧ j≤stop p := by
  have lg : 0<p.log2 := by
    by_contra! bad
    have h := Nat.lt_log2_self (n:=p)
    rw [show p.log2=0 by omega] at h
    have := pr.two_le
    omega
  constructor
  · unfold start
    split
    · subst p; exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp vl
    split
    · subst p
      apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
      exact (by decide : 3^250≤(2:ℕ)^400).trans vl
    apply Nat.div_le_of_le_mul
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact vl.trans (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
  unfold stop
  split
  · subst p
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    exact vh.le.trans (by decide)
  apply (Nat.le_div_iff_mul_le lg).mpr
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [mul_comm j,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.log2_self_le pr.ne_zero) j).trans vh.le

theorem clear_sound (pr : p.Prime) (vl : 2^400≤p^j) (vh : p^j<2^640)
    (low : 1155≤s) (high : s<2^18) (big : 2^400≤X^2)
    (eq : num p j = s*(X^2-1)) (step : stride p∣s-2) (check : clear p=true) :
    False := by
  obtain ⟨js,jt⟩ := exponent_range pr vl vh
  obtain ⟨t,h⟩ := step
  rw [clear,ite_eq_left pr] at check
  apply cells_sound low high big eq js jt (show s=2+stride p*t by omega) (Nat.zero_le _) _ check
  have pos : 0<stride p := by
    unfold stride
    split
    · decide
    exact Nat.pow_pos pr.pos
  have le : t≤(2^18-3)/stride p := by
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    omega
  rw [Nat.zero_add]
  exact le.trans_lt Nat.lt_log2_self

end ErdosWoods.Three.RepeatedCofactor
