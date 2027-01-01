import Match.ShortCenterScan

/-! # The two stopping bounds in the small center search -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.ShortCenter

variable {d V m i n t X p j : ℕ}

theorem range_sound (hi : t≤m) (lo : i≤t) (endpt : t<i+2^n)
    (check : range d V m i n=true) : test (d*t) V=true := by
  induction n generalizing i with
  | zero =>
    have h : Nat.ble t m=true := Nat.ble_eq.mpr hi
    rw [range,show i=t by omega,h,Bool.not_true,Bool.false_or] at check
    exact check
  | succ n ih =>
    rw [range,Bool.and_eq_true] at check
    rw [pow_succ] at endpt
    rcases lt_or_ge t (i+2^n) with h|h
    · exact ih lo h check.1
    exact ih h (by omega) check.2

theorem block_sound (hp : p.Prime) (dv : step p∣X) (big : 1000<X)
    (high : X*V≤3*2^72) (vp : 0<V) (small : 2^22*(X^2-1)≤V)
    (gap : X^2-1∣2*(V-1)) (ne : ¬V∣X^8)
    (check : range (step p) V (cutoff V/step p) 0 ((cutoff V/step p).log2+1)=true) :
    X=4304 := by
  have pos : 0<step p := by unfold step; split; decide; exact hp.pos
  have up : X≤cutoff V := by
    unfold cutoff
    refine le_min (Nat.le_sqrt.mpr ?_) ((Nat.le_div_iff_mul_le vp).mpr high)
    have h : X^2-1≤V/2^22 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
      rw [mul_comm];exact small)
    rw [sq] at h
    omega
  obtain ⟨t,e⟩ := dv
  have le : t≤cutoff V/step p := (Nat.le_div_iff_mul_le pos).mpr
    (by rw [mul_comm,←e];exact up)
  have hit := range_sound le (Nat.zero_le _) (by
    rw [Nat.zero_add];exact le.trans_lt Nat.lt_log2_self) check
  rw [←e,test] at hit
  have h : Nat.beq (Nat.mod (Nat.mul 2 (Nat.sub V 1)) (Nat.sub (Nat.pow X 2) 1)) 0=true :=
    Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd gap)
  rw [h,Bool.not_true,Bool.or_false] at hit
  simp only [Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at hit
  rcases hit with (le|eq)|bad
  · omega
  · exact eq
  · exact False.elim (ne (Nat.dvd_of_mod_eq_zero bad))

theorem sound (hp : p.Prime) (dv : step p∣X) (big : 1000<X)
    (high : X*p^j≤3*2^72) (small : 2^22*(X^2-1)≤p^j)
    (gap : X^2-1∣2*(p^j-1)) (ne : ¬p^j∣X^8)
    (lo : 9≤j) (check : row p=true) : X=4304 := by
  have smallV : p^j < 2^64 := by
    have := Nat.mul_le_mul_right (p^j) (show 1001≤X by omega)
    omega
  have hi : j<64 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left hp.two_le j).trans_lt smallV)
  rw [row,ite_eq_left hp,List.all_eq_true] at check
  have h := check (j-9) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  exact block_sound hp dv big high (Nat.pow_pos hp.pos) small gap ne h

end ErdosWoods.Three.ShortCenter
