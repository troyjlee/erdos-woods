import Three.BeneluxRegularTwentyNine

/-! # Simultaneous growth for an odd center on the second chain -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Regular

private theorem fast {t a : ℕ} (ap : 1≤a) (p : 0<t) (k : ℕ) :
    t^(2*k+2)<(pair t a (k+1)).1 ∧ t^(2*k+1)<(pair t a (k+1)).2 := by
  induction k with
  | zero =>
    norm_num [pair]
    constructor <;> nlinarith only [ap,Nat.mul_le_mul_left t ap,Nat.mul_le_mul_left (t^2) ap,p]
  | succ k ih =>
    rw [pair_step]
    have f : t^(2*k.succ+1)<(pair t a (k+1)).2+t*(pair t a (k+1)).1 := by
      rw [show 2*k.succ+1=2*k+2+1 by omega,pow_succ']
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih.1 p) (Nat.le_add_left _ _)
    refine ⟨?_,f⟩
    rw [show 2*k.succ+2=2*k.succ+1+1 by omega,pow_succ']
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left f p) (Nat.le_add_left _ _)

private theorem height_aux {R S t p : ℕ} (r:t^p<R^2) (s:t^p<S^2)
    (lo:2^938≤t^p) (cost : 4^429 * t^(2*429) ≤ t^(p*8)) :
    2^938<R*S ∧ (4*t^2)^429<R^16 ∧ (4*t^2)^429<S^16 := by
  have bound (u:ℕ) (v:t^p<u^2) :(4*t^2)^429<u^16 := by
    calc
      _ = 4^429 * t^(2*429) := by rw [mul_pow,←pow_mul]
      _ ≤ t^(p*8) := cost
      _ < _ := by
        rw [pow_mul,show 16=2*8 by rfl,pow_mul]
        exact Nat.pow_lt_pow_left v (by decide)
  refine ⟨?_,bound R r,bound S s⟩
  have hh := Nat.mul_lt_mul_of_lt_of_le (lo.trans_lt r) (lo.trans s.le)
    (show 0<S^2 by omega)
  rw [←pow_two (2^938),←mul_pow] at hh
  by_contra! bad
  exact hh.not_ge (Nat.pow_le_pow_left bad 2)

private theorem height {R S a k t : ℕ} (e : a+1=t) (b : pair t a k=(R^2,S^2))
    (h : (241≤t ∧ 61≤k ∧ k%60=1) ∨ (89≤t ∧ 73≤k ∧ k%60=13)) :
    89≤t ∧ 2^938<R*S ∧ (4*t^2)^429<R^16 ∧ (4*t^2)^429<S^16 := by
  have p : 0<t := by omega
  have f := fast (by omega : 1≤a) p (k-1)
  rw [show k-1+1=k by omega,b] at f
  refine ⟨by omega,?_⟩
  rcases h with h|h
  · refine height_aux (p:=121)
      ((Nat.pow_le_pow_right p (by omega : 121≤2*(k-1)+2)).trans_lt f.1)
      ((Nat.pow_le_pow_right p (by omega : 121≤2*(k-1)+1)).trans_lt f.2)
      (le_trans (by decide : (2:ℕ)^938≤241^121) (Nat.pow_le_pow_left h.1 _)) ?_
    rw [show 121*8=110+2*429 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : (4:ℕ)^429≤241^110)
      (Nat.pow_le_pow_left h.1 _))
  refine height_aux (p:=145)
    ((Nat.pow_le_pow_right p (by omega : 145≤2*(k-1)+2)).trans_lt f.1)
    ((Nat.pow_le_pow_right p (by omega : 145≤2*(k-1)+1)).trans_lt f.2)
    (le_trans (by decide : (2:ℕ)^938≤89^145) (Nat.pow_le_pow_left h.1 _)) ?_
  rw [show 145*8=302+2*429 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ (le_trans (by decide : (4:ℕ)^429≤89^302)
    (Nat.pow_le_pow_left h.1 _))

theorem odd_height {R S M : ℕ} {t : ℤ} (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (ox : (R*S)%2=1) (odd : t%2=1)
    (eq : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1))
    (me : (M:ℤ)*(((R*S:ℕ):ℤ)^2-1)=(R:ℤ)^16*(((R*S:ℕ):ℤ)^2)-1)
    (pr : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ ((R*S:ℕ):ℤ)^2-1) :
    89≤t.natAbs ∧ 2^938<R*S ∧ 4≤(4*t^2-25).natAbs ∧
      (4*t^2-25).natAbs^429<R^16 ∧ ((R*S:ℕ):ℤ)^2 ≡ 1 [ZMOD 5] ∧ (M%5=2 ∨ M%5=3) := by
  have data : t.natAbs%8=1 ∧ t∣((R*S:ℕ):ℤ)^2+1 ∧
      ∃ a k, a+1=t.natAbs ∧ (pair t.natAbs a k = (R^2,S^2) ∨ pair t.natAbs a k = (S^2,R^2)) ∧
        k%12=1 ∧ 13≤k := by
    rcases le_total 0 t with p|p
    · obtain ⟨h,d,a,k,e,b,r,u⟩ := second_seed (t:=t.natAbs) (by omega) rp sp cop ox (by
        push_cast at eq;zify;rw [abs_of_nonneg p]; linarith only [eq])
      rw [Int.natCast_natAbs,abs_of_nonneg p] at d
      exact ⟨h,d,a,k,e,.inl b,r,u⟩
    obtain ⟨h,d,a,k,e,b,r,u⟩ := second_seed (t:=t.natAbs) (by omega) sp rp cop.symm
      (by rw [mul_comm];exact ox) (by
        push_cast at eq;zify;rw [abs_of_nonpos p]; linarith only [eq])
    rw [Int.natCast_natAbs,abs_of_nonpos p,neg_dvd,mul_comm S R] at d
    exact ⟨h,d,a,k,e,.inr b,r,u⟩
  obtain ⟨low,d,a,k,e,b,idx,hp⟩ := data
  have nz : ((R*S:ℕ):ℤ)^2-1 ≠ 0 := by
    have w : 1<R*S := by nlinarith
    have : 1<(R*S)^2 := by nlinarith
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast this))
  obtain ⟨m,x,f⟩ := second_five (R:=(R:ℤ)) (S:=(S:ℤ)) (by push_cast;rfl)
    nz (by omega) low d eq me pr
  have dv : (t.natAbs:ℤ)∣((R*S:ℕ):ℤ)^2+1 := by rw [Int.natCast_natAbs,abs_dvd];exact d
  have z : 89≤t.natAbs ∧ 2^938<R*S ∧ (4*t.natAbs^2)^429<R^16 := by
    rcases b with b|b
    · obtain ⟨q,g,h,_⟩ := height e b (parameters e b dv low idx hp (second_period e f idx b x))
      exact ⟨q,g,h⟩
    rw [mul_comm R S] at dv x
    obtain ⟨q,g,_,h⟩ := height e b (parameters e b dv low idx hp (second_period e f idx b x))
    exact ⟨q,by rwa [mul_comm],h⟩
  have v : ((4*t.natAbs^2 : ℕ):ℤ)=4*t^2 := by simp
  have u := Nat.pow_le_pow_left z.1 2
  have dsmall : (4*t^2-25).natAbs ≤ 4*t.natAbs^2 := by omega
  exact ⟨z.1,z.2.1,by omega,(Nat.pow_le_pow_left dsmall 429).trans_lt z.2.2,x,m⟩

#print axioms odd_height
end ErdosWoods.Three.Benelux.Regular
