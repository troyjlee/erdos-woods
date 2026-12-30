import Three.BeneluxRegularParameter

/-! # Comparing the two squares in a long parameter orbit

The terminal ratio q is below the positive root of q²=tq+1.
Thus successive coordinates grow faster than the corresponding powers
of q. This gives a clean exponent comparison without rounding q up. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Regular

private theorem orbit_lower {a t : ℕ} {q : ℚ} (ap : 1≤a) (tp : 0<t)
    (qp : 1<q) (eq : q^2<t*q+1) (k : ℕ) :
    q^(2*k+2)<((pair t a (k+1)).1:ℚ) ∧ q^(2*k+1)<((pair t a (k+1)).2:ℚ) := by
  have p : 0<(t:ℚ) := by exact_mod_cast tp
  have a1 : 1≤(a:ℚ) := by exact_mod_cast ap
  have step (n : ℕ) : q^(n+2) < q^n + (t:ℚ)*q^(n+1) := by
    have v := mul_lt_mul_of_pos_left eq (pow_pos (by linarith : 0<q) n)
    rw [pow_add,pow_succ q n];linarith only [v]
  induction k with
  | zero =>
    have n : q < 1+(t:ℚ)*a := by
      have l : q < (t:ℚ)+1 := by nlinarith
      linarith only [l,mul_le_mul_of_nonneg_left a1 p.le]
    norm_num only [pair,Nat.mul_zero,Nat.zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_one,pow_one]
    exact ⟨by linarith only [a1,mul_lt_mul_of_pos_left n p,eq],n⟩
  | succ k ih =>
    rw [pair_step]
    simp only [Nat.cast_add,Nat.cast_mul]
    have v : q^(2*k.succ+1) < (pair t a (k+1)).2 + (t:ℚ)*(pair t a (k+1)).1 := by
      rw [show 2*k.succ+1=2*k+1+2 by omega]
      exact (step (2*k+1)).trans (add_lt_add ih.2 (mul_lt_mul_of_pos_left ih.1 p))
    refine ⟨?_,v⟩
    rw [show 2*k.succ+2=2*k+2+2 by omega]
    rw [show 2*k.succ+1=2*k+2+1 by omega] at v
    exact (step (2*k+2)).trans (add_lt_add ih.1 (mul_lt_mul_of_pos_left v p))

theorem orbit_balance {t R S a k j : ℕ} (tp : 0<t) (rp : 1<R) (sp : 1<S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2)
    (ap : 1≤a) (b : pair t a k=(R^2,S^2)) (kp : 0<k) (jp : j≤2*k-1) :
    S<R ∧ R^j<S^(j+1) := by
  have l : S<R := by
    have a : t<t*R^2*S^2 := by
      rw [mul_assoc]
      exact lt_mul_of_one_lt_right tp ((show 1<R^2 by nlinarith).trans_le
        (Nat.le_mul_of_pos_right _ (by positivity)))
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) 2
    omega
  have vp : (0:ℚ)<S^2 := by positivity
  let q : ℚ := (R:ℚ)^2/S^2
  have qp : 1<q := (one_lt_div vp).mpr (by exact_mod_cast Nat.pow_lt_pow_left l (by decide : 2≠0))
  have qeq : q^2<t*q+1 := by
    unfold q
    field_simp
    have u : ((R:ℚ)^2)^2+t=((S:ℚ)^2)^2+t*R^2*S^2 := by exact_mod_cast eq
    linarith only [u,(by exact_mod_cast tp : (0:ℚ)<t)]
  have c := (orbit_lower ap tp qp qeq (k-1)).2
  rw [show k-1+1=k by omega,b] at c
  have h : q^j<(S:ℚ)^2 := by
    push_cast at c
    exact (pow_le_pow_right₀ qp.le (by omega : j≤2*(k-1)+1)).trans_lt c
  unfold q at h
  rw [div_pow,div_lt_iff₀ (by positivity)] at h
  rw [←pow_succ',←pow_mul,←pow_mul,mul_comm 2 j,mul_comm 2 (j+1),pow_mul,pow_mul] at h
  refine ⟨l,lt_of_not_ge fun e => h.not_ge ?_⟩
  exact_mod_cast Nat.pow_le_pow_left e 2

#print axioms orbit_balance
end ErdosWoods.Three.Benelux.Regular
