import Three.BeneluxSeventhPlusEstimate
import Three.BeneluxSeventhPlusCheck

/-! # The adjusted square cannot divide eight times the fourteenth power -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus

private theorem checked {A d : ℕ} (ap : 129≤A) (res : A%8=1)
    (l : 28039944≤(A+13)*d) (h : (A+13)*d≤28189944)
    (extra : 65537≤A → 28114234≤(A+13)*d ∧ (A+13)*d≤28115654) :
    check27 A d = true := by
  by_cases high : 65537≤A
  · obtain ⟨p,q⟩ := extra high
    have dp : 1≤d := by
      by_contra bad
      rw [show d=0 by omega,mul_zero] at p
      contradiction
    have r := Nat.mul_le_mul_right d (show 65550≤A+13 by omega)
    have t := second_at p (by omega)
    unfold second at t
    have u := Sixth.block_at dp (by omega : d<1+430) t
    simpa [test,Nat.mul_div_cancel _ dp,res] using u
  have t := row_at (i:=(A-129)/8) (by omega) (by omega)
  unfold row at t
  rw [show 129+8*((A-129)/8)=A by omega] at t
  have l' : 28039944/(A+13) ≤ d := by
    have p := Nat.div_le_div_right l (c:=A+13)
    rwa [Nat.mul_div_cancel_left _ (by omega : 0<A+13)] at p
  have u' : d ≤ 28189944/(A+13) :=
    (Nat.le_div_iff_mul_le (by omega : 0<A+13)).mpr (by rw [mul_comm];exact h)
  exact Sixth.block_at l' (by omega) t

theorem excludes {A z k : ℤ} (ap : 129≤A) (res : A%8=1) (small : k^2 < 2^32*A^11)
    (dvd : k∣A^14) (eq : z^2=A^14+16*A^13-8*k) : False := by
  obtain ⟨d,e,l,h,w⟩ := bracket ap res small eq
  have dp : 0<d := pos_of_mul_pos_right (lt_of_lt_of_le (by decide : (0:ℤ)<28039944) l)
    (by omega : 0≤A+13)
  have ha : (A.toNat:ℤ)=A := by omega
  have hd : (d.toNat:ℤ)=d := by omega
  have i : check27 A.toNat d.toNat = true := by
    apply checked (by omega) (by omega)
    · zify;rw [ha,hd];exact l
    · zify;rw [ha,hd];exact h
    intro b
    zify
    rw [ha,hd]
    exact w (by omega)
  have dv : A^14+16*A^13-(polynomial A+2*(2162688-d))^2∣8*A^14 := by
    rw [←e,sq_abs,eq,sub_sub_cancel]
    exact mul_dvd_mul_left 8 dvd
  unfold check27 at i
  rw [ha,hd,Int.emod_eq_zero_of_dvd dv] at i
  contradiction

#print axioms excludes
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus
