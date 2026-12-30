import Three.BeneluxRegularLength

/-! # Size of the regular parameter in the even-center case -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular

private theorem fast {t : ℕ} (p : 0<t) (k : ℕ) :
    t^(2*k+2)<(pair t 1 (k+1)).1 ∧ t^(2*k+1)<(pair t 1 (k+1)).2 := by
  induction k with
  | zero =>
    norm_num [pair]
    nlinarith
  | succ k ih =>
    rw [pair_step]
    have a : 0<(pair t 1 (k+1)).2 := by omega
    have f : t^(2*k.succ+1)<(pair t 1 (k+1)).2+t*(pair t 1 (k+1)).1 := by
      rw [show 2*k.succ+1=2*k+2+1 by omega,pow_succ']
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih.1 p) (Nat.le_add_left _ _)
    refine ⟨?_,f⟩
    rw [show 2*k.succ+2=2*k.succ+1+1 by omega,pow_succ']
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left f p) (Nat.le_add_left _ _)

private theorem big {R S t : ℕ} (odd : t%2=1) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (div : 10∣R*S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    (t=1 ∨ 15≤t) ∧ t^21<R^2 ∧ t^21<S^2 := by
  obtain ⟨k,e,kp,_⟩ := long_index odd rp sp cop div eq
  obtain ⟨a,b,c,d⟩ := parity odd rp sp cop eq
  have a : t=1 ∨ 15≤t := by
    rcases d with h|h|h
    · omega
    · omega
    have u : R^2%2=S^2%2 := by have := h.2.2.1;omega
    rw [Nat.pow_mod,Nat.pow_mod S] at u
    have j := Nat.prime_two.dvd_mul.mp (by omega : 2∣R*S)
    have n : ¬(2∣R ∧ 2∣S) := fun h =>
      Nat.prime_two.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
    rcases (show R%2=0 ∧ S%2=1 ∨ R%2=1 ∧ S%2=0 by omega) with ⟨i,j⟩|⟨i,j⟩ <;>
      rw [i,j] at u <;> contradiction
  have p : 0<t := by omega
  have f := fast p (k-1)
  rw [show k-1+1=k by omega,e] at f
  exact ⟨a,(Nat.pow_le_pow_right p (by omega : 21≤2*(k-1)+2)).trans_lt f.1,
    (Nat.pow_le_pow_right p (by omega : 21≤2*(k-1)+1)).trans_lt f.2⟩

private theorem far {R S t : ℕ} (odd : t%2=1) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (div : 10∣R*S) (large : 15≤t)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) : 2^105<R*S := by
  obtain ⟨k,e,kp,u⟩ := long_index odd rp sp cop div eq
  have p : 0<t := by omega
  have f := fast p (k-1)
  rw [show k-1+1=k by omega,e] at f
  have z : 2^105≤t^(2*(k-1)+1) := by
    by_cases b : k=11
    · have ht : 32≤t := by
        by_contra! h
        have test : ∀ t : Fin 32, 15≤t.val → t.val%2=1 →
            ((pair t 1 11).1.sqrt)^2≠(pair t 1 11).1 ∨
            ((pair t 1 11).2.sqrt)^2≠(pair t 1 11).2 := by decide +kernel
        rw [b] at e
        have a := test ⟨t,h⟩ large odd
        simp [e] at a
      rw [b]
      exact le_trans (by decide : (2:ℕ)^105≤32^21) (Nat.pow_le_pow_left ht 21)
    have big : 19≤k := by omega
    exact le_trans (by decide : (2:ℕ)^105≤15^37)
      ((Nat.pow_le_pow_left large 37).trans (Nat.pow_le_pow_right p (by omega)))
  have a : 2^105<R^2 := lt_of_le_of_lt (z.trans (Nat.pow_le_pow_right p (by omega))) f.1
  have b : 2^105<S^2 := z.trans_lt f.2
  by_contra! bad
  linarith only [Nat.pow_le_pow_left bad 2,Nat.mul_lt_mul_of_lt_of_le a b.le
    (show 0<S^2 by positivity)]

theorem divisor_height {R S : ℕ} {t : ℤ} (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (high : 60∣R*S)
    (eq : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1)) :
    (4*t^2-25).natAbs=21 ∨ 2^105<R*S ∧ (4*t^2-25).natAbs^65<R^16 := by
  have q := even_multiple rp sp cop (by omega) eq
  have o : t.natAbs%2=1 := by omega
  have aux : (t.natAbs=1 ∨ 15≤t.natAbs) ∧ t.natAbs^21<R^2 := by
    rcases le_total 0 t with p|p
    · have a := big o rp sp cop (by omega) (by
        push_cast at eq;zify;rw [abs_of_nonneg p];linarith only [eq])
      exact ⟨a.1,a.2.1⟩
    have a := big o sp rp cop.symm (by rw [mul_comm];omega) (by
      push_cast at eq;zify;rw [abs_of_nonpos p];linarith only [eq])
    exact ⟨a.1,a.2.2⟩
  rcases aux.1 with f|f
  · rcases (show t=1 ∨ t= -1 by omega) with rfl|rfl <;> left <;> decide
  right
  constructor
  · rcases le_total 0 t with p|p
    · exact far o rp sp cop (by omega) f (by
        push_cast at eq;zify;rw [abs_of_nonneg p];linarith only [eq])
    rw [mul_comm R S]
    exact far o sp rp cop.symm (by rw [mul_comm];omega) f (by
      push_cast at eq;zify;rw [abs_of_nonpos p];linarith only [eq])
  have a : 4^65 ≤ t.natAbs^38 := le_trans (by decide : (4:ℕ)^65≤15^38)
    (Nat.pow_le_pow_left f 38)
  have d : (4*t^2-25).natAbs ≤ 4*t.natAbs^2 := by
    have v : ((4*t.natAbs^2 : ℕ):ℤ)=4*t^2 := by simp
    have u := Nat.pow_le_pow_left f 2
    omega
  calc
    _ ≤ (4*t.natAbs^2)^65 := Nat.pow_le_pow_left d 65
    _ ≤ (t.natAbs^21)^8 := by
      rw [mul_pow,←pow_mul,←pow_mul,show 21*8=38+2*65 by decide,pow_add]
      exact Nat.mul_le_mul_right _ a
    _ < _ := by rw [show 16=2*8 by decide,pow_mul];exact Nat.pow_lt_pow_left aux.2 (by decide)

#print axioms divisor_height
end ErdosWoods.Three.Benelux.Regular
