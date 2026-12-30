import Three.BeneluxRegularParameter

/-! # Simultaneous growth on both orbits for an even parameter -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192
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
    (lo:2^297≤t^p) (cost : 4^117 * t^(2*117) ≤ t^(p*8)) :
    2^297<R*S ∧ (4*t^2)^117<R^16 ∧ (4*t^2)^117<S^16 := by
  have bound (u:ℕ) (v:t^p<u^2) :(4*t^2)^117<u^16 := by
    calc
      _ = 4^117 * t^(2*117) := by rw [mul_pow,←pow_mul]
      _ ≤ t^(p*8) := cost
      _ < _ := by
        rw [pow_mul,show 16=2*8 by rfl,pow_mul]
        exact Nat.pow_lt_pow_left v (by decide)
  refine ⟨?_,bound R r,bound S s⟩
  have hh := Nat.mul_lt_mul_of_lt_of_le (lo.trans_lt r) (lo.trans s.le)
    (show 0<S^2 by omega)
  rw [←pow_two (2^297),←mul_pow] at hh
  by_contra! bad
  exact hh.not_ge (Nat.pow_le_pow_left bad 2)

private theorem budget {t p : ℕ} (tp : 0<t) (pp : 33≤p) (lo : 2^297≤t^p) :
    4^117*t^(2*117) ≤ t^(p*8) := by
  suffices q : (4^117*t^(2*117))^33 ≤ (t^(p*8))^33 from
    le_of_not_gt (fun h => q.not_gt (Nat.pow_lt_pow_left h (by decide)))
  rw [mul_pow,show ((4:ℕ)^117)^33=(2^297)^26 by decide +kernel,←pow_mul t 234 33,←pow_mul t (p*8) 33]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 26)).trans ?_
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

theorem even_parameter_growth {t R S : ℕ} (tp : 0<t) (te : t%2=0)
    (rp : 1<R) (sp : 1<S) (cop : R.Coprime S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    2^297<R*S ∧ (4*t^2)^117<R^16 ∧ (4*t^2)^117<S^16 := by
  obtain ⟨a,k,ap,b,kp,l,_⟩ := even_orbit tp te rp sp cop eq
  have c := fast ap tp (k-1)
  rw [show k-1+1=k by omega,b] at c
  exact height_aux ((Nat.pow_le_pow_right tp (by omega : 2*(k-1)+1≤2*(k-1)+2)).trans_lt c.1)
    c.2 l (budget tp (by omega) l)

theorem double_height {R S : ℕ} {t : ℤ} (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (te : t%2=0)
    (eq : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1)) :
    2^297<R*S ∧ 4≤(4*t^2-25).natAbs ∧ (4*t^2-25).natAbs^117<R^16 := by
  have tp : 2≤t.natAbs := by
    have ne : t≠0 := by
      intro z
      rw [z,zero_mul,sub_eq_zero] at eq
      have e := Nat.pow_left_inj (by decide : 4≠0) |>.mp (by exact_mod_cast eq : R^4=S^4)
      rw [e,Nat.coprime_self] at cop
      omega
    omega
  have g : 2^297<R*S ∧ (4*t.natAbs^2)^117<R^16 := by
    rcases le_total 0 t with h|h
    · obtain ⟨p,q,_⟩ := even_parameter_growth (t:=t.natAbs) (by omega) (by omega) rp sp cop (by
        push_cast at eq;zify;rw [abs_of_nonneg h];linarith only [eq])
      exact ⟨p,q⟩
    obtain ⟨p,_,q⟩ := even_parameter_growth (t:=t.natAbs) (by omega) (by omega) sp rp cop.symm (by
      push_cast at eq;zify;rw [abs_of_nonpos h];linarith only [eq])
    exact ⟨by rwa [mul_comm],q⟩
  have v : ((4*t.natAbs^2 : ℕ):ℤ)=4*t^2 := by simp
  have u := Nat.pow_le_pow_left tp 2
  have dsmall : (4*t^2-25).natAbs ≤ 4*t.natAbs^2 := by omega
  refine ⟨g.1,?_,(Nat.pow_le_pow_left dsmall 117).trans_lt g.2⟩
  by_cases h : t.natAbs=2
  · rw [h] at v;omega
  have := Nat.pow_le_pow_left (by omega : 3≤t.natAbs) 2
  omega

#print axioms double_height
end ErdosWoods.Three.Benelux.Regular
