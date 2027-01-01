import Match.Adjacent

/-!
# A divisibility test using just the prime powers of the smaller center

Write P=p^e and Q=q^m. Suppose V=p^a q^b has a≥9e. Round b up to
the next even multiple of m and a up to a multiple of e. The rounding
factor R divides P Q² and 2R is smaller than X²−1. We can therefore
recover 2R as a remainder of 2P^i for some i≥3. This removes b and
replaces each interval of e exponents a by a single test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1800
namespace ErdosWoods.Three.PowerRemainder

private theorem round_up {e m a b : ℕ} (ep : 0<e) (jump : 9*e≤a) (low : b<6*m) :
    ∃ i d r t : ℕ, 3 ≤ i ∧ r<e ∧ t≤2*m ∧ a+r=(i+2*d)*e ∧
      b+t=2*d*m ∧ (i+1)*e≤a := by
  obtain ⟨d,dlo,dhi,dl,dh⟩ :
      ∃ d : ℕ, 1≤d ∧ d≤3 ∧ b≤2*d*m ∧ 2*d*m≤b+2*m := by
    rcases le_or_gt b (2*m) with h|h
    · exact ⟨1,by decide,by decide,by norm_num;omega,by norm_num⟩
    rcases le_or_gt b (4*m) with h'|h'
    · exact ⟨2,by decide,by decide,by norm_num;omega,by norm_num;omega⟩
    exact ⟨3,by decide,by decide,by norm_num;omega,by norm_num;omega⟩
  let k := (a-1)/e+1
  have bounds : a≤k*e ∧ k*e<a+e := by
    have l := Nat.mul_div_le (a-1) e
    have u := Nat.lt_mul_div_succ (a-1) ep
    rw [mul_add,mul_one] at u
    unfold k
    rw [mul_comm,mul_add,mul_one]
    omega
  have nine : 9≤k := Nat.le_of_mul_le_mul_right (jump.trans bounds.1) ep
  refine ⟨k-2*d,d,k*e-a,2*d*m-b,by omega,by omega,by omega,?_,by omega,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 2*d≤k)]
    omega
  have l := Nat.mul_le_mul_right e (show k-2*d+1+1≤k by omega)
  rw [add_mul _ 1,one_mul] at l
  omega

private theorem small {p q e m r t : ℕ} (hp : 2≤p) (hq : 2≤q)
    (mp : 0<m) (hr : r<e) (ht : t≤2*m) :
    2*(p^r*q^t)<(p^e*q^m)^2-1 := by
  have pp : 2≤p^e := hp.trans (Nat.le_self_pow (by omega : e≠0) p)
  have qp : 2≤q^m := hq.trans (Nat.le_self_pow mp.ne' q)
  have bound : 2*p^r ≤ p^e := by
    calc
      _ ≤ p*p^r := Nat.mul_le_mul_right _ hp
      _ = p^(r+1) := (pow_succ' _ _).symm
      _ ≤ p^e := Nat.pow_le_pow_right (by omega) hr
  have v := Nat.mul_le_mul bound (Nat.pow_le_pow_right (by omega : 0<q) ht)
  rw [mul_assoc 2,mul_comm 2 m,pow_mul] at v
  have high := Nat.mul_le_mul_right (p^e*(q^m)^2) pp
  have l : 2≤p^e*(q^m)^2 :=
    pp.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  rw [mul_pow,sq (p^e),mul_assoc]
  omega

theorem index {X p q e m a b : ℕ} (hp : 2≤p) (hq : 2≤q) (ep : 0<e) (mp : 0<m)
    (shape : X=p^e*q^m) (large : 1000<X) (jump : 9*e≤a)
    (height : (p^a*q^b)^5<2^147*X^13)
    (per : 2*(p^a*q^b) ≡ 2 [MOD X^2-1]) :
    (p^e)^45<2^147*X^13 ∧ ∃ i : ℕ, 3 ≤ i ∧
      (p^e)^(5*(i+1))<2^147*X^13 ∧ (2*(p^e)^i%(X^2-1))∣2*X^2 := by
  have pp : 0<p := by omega
  have qp : 0<q := by omega
  have up (n : ℕ) (h : n*e≤a) : (p^e)^(5*n)<2^147*X^13 := by
    rw [mul_comm 5,pow_mul,←pow_mul p,mul_comm e]
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_right pp h).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos qp : 0<q^b))) 5).trans_lt height
  have low : b<6*m := by
    by_contra! h
    have l : X^6≤p^a*q^b := by
      rw [shape,mul_pow,←pow_mul,←pow_mul]
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right pp (by omega)
      exact Nat.pow_le_pow_right qp (by omega)
    have wide := (Nat.pow_le_pow_left l 5).trans_lt height
    apply wide.not_ge
    calc
      _ ≤ X^17*X^13 := Nat.mul_le_mul_right _
        ((by decide : (2:ℕ)^147≤1000^17).trans (Nat.pow_le_pow_left large.le _))
      _ = _ := by ring
  obtain ⟨i,d,r,t,ilo,hr,ht,ra,tb,hi⟩ := round_up ep jump low
  refine ⟨up 9 jump,i,ilo,up _ hi,?_⟩
  have form : (p^a*q^b)*(p^r*q^t)=(p^e)^i*(X^2)^d := by
    rw [mul_mul_mul_comm,←pow_add,←pow_add,ra,tb,shape,←pow_mul (p^e*q^m),
      mul_pow,←pow_mul,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
    ring_nf
  have step : X^2 ≡ 1 [MOD X^2-1] :=
    ((Nat.modEq_iff_dvd' (show 1≤X^2 from Nat.pow_pos (by omega))).mpr (dvd_refl _)).symm
  have mo := per.mul_right (p^r*q^t)
  rw [mul_assoc,form,←mul_assoc] at mo
  have f := (step.pow d).mul_left (2*(p^e)^i)
  rw [one_pow,mul_one] at f
  have z := f.symm.trans mo
  have sm : 2*(p^r*q^t)<X^2-1 := by rw [shape];exact small hp hq mp hr ht
  rw [show 2*(p^e)^i%(X^2-1)=2*(p^r*q^t) from
    Eq.trans z (Nat.mod_eq_of_lt sm),shape,mul_pow,←pow_mul,←pow_mul]
  exact mul_dvd_mul_left _ (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
    (Nat.pow_dvd_pow _ (by omega)))

#print axioms index
end ErdosWoods.Three.PowerRemainder
