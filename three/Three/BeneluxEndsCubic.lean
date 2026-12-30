import Three.BeneluxEndsCertificates
import Three.BeneluxEndsZero

/-! # Two ranges for the cubic test at the endpoints -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem smaller {Z s J : ℤ} (high : 1000000≤Z) (lo : 1155≤s)
    (k : s<3520*Z) (e : J*Q Z s=jn Z s) (ok : 0<J → 6≤J) : s<600*Z := by
  have t : 0<s := by omega
  have z : 0<Z := by omega
  have q : 0<Q Z s := by
    have y : 0<Z-1 := by omega
    unfold Q
    positivity
  have a : 0<jn Z s+s^2*(44+20436*Z)-3520*Z*s*(44+20436*Z) := by
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le high
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le lo
    unfold jn
    ring_nf;positivity
  have b : 0<jn Z s := by
    linarith only [a,mul_lt_mul_of_pos_right k (show 0<s*(44+20436*Z) by positivity)]
  have j := ok (pos_of_mul_pos_left (e.trans_gt b) q.le)
  by_contra! bad
  have h : jn Z s<6*Q Z s := by
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le bad
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le high
    unfold jn Q
    apply sub_pos.mp
    ring_nf;positivity
  linarith only [e,h,mul_le_mul_of_nonneg_right j q.le]

private theorem narrow {Z s : ℤ} (high : 100000000≤Z ∨ 31000000≤Z ∧ Z≤s)
    (p : 8000000≤s) (lo : Z≤120*s) (up : s<600*Z) :
    -Q Z s<cn Z s ∧ cn Z s<Q Z s := by
  have z : 0<Z := by omega
  have t : 0<s := by omega
  have w : 4496*Z^3+22528*s^3≤(Z-17000000)*s^2*Z := by
    rcases le_or_gt Z s with a|a
    · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z.le a 2) z.le,
        mul_le_mul_of_nonneg_left up.le (sq_nonneg s),show 0≤s^2*Z by positivity,
        mul_le_mul_of_nonneg_right (show 31000000≤Z by omega) (show 0≤s^2*Z by positivity)]
    have big : 100000000≤Z := by omega
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z.le lo 2) z.le,
      mul_le_mul_of_nonneg_left a.le (sq_nonneg s),show 0≤s^2*Z by positivity,
      mul_le_mul_of_nonneg_right big (show 0≤s^2*Z by positivity)]
  suffices 0<Q Z s+cn Z s ∧
      0<Q Z s-cn Z s+4496*Z^3+22528*s^3-(Z-17000000)*s^2*Z by
    constructor <;> linarith only [this.1,this.2,w]
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le (show 31000000≤Z by omega)
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le p
  unfold Q cn
  constructor <;> ring_nf <;> positivity

private theorem far {Z s : ℤ} (high : 1000000≤Z) (p : 120000≤s)
    (a : 16*Z≤s^2) (b : 120*s≤Z) : -Q Z s<hn Z s ∧ hn Z s<Q Z s := by
  have z : 0<Z := by omega
  have t : 0<s := by omega
  have w : 240*s^3*Z≤2*s^2*Z^2 := by
    linarith only [mul_le_mul_of_nonneg_left b (show 0≤s^2*Z by positivity)]
  have u : 16*Z^3≤s^2*Z^2 := by linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg Z)]
  suffices 0<3*(Q Z s+hn Z s)+240*s^3*Z-2*s^2*Z^2 ∧
      0<Q Z s-hn Z s+16*Z^3-s^2*Z^2 by
    constructor <;> linarith only [this.1,this.2,w,u]
  obtain ⟨i,hi,rfl⟩ := exists_nonneg_add_of_le high
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le p
  unfold Q hn
  constructor <;> ring_nf <;> positivity

private theorem zero {q a b : ℤ} (p : 0<q) (e : a*q=b) (lo : -q<b) (hi : b<q) :
    b=0 := by
  rcases lt_trichotomy a 0 with l|h|r
  · linarith only [e,lo,mul_le_mul_of_nonneg_right (show a≤-1 by omega) p.le]
  · rw [←e,h,zero_mul]
  linarith only [e,hi,mul_le_mul_of_nonneg_right (show 1≤a by omega) p.le]

theorem ranges {Z s S J C H : ℤ} (high : 1000000≤Z) (lo : 1155≤s)
    (u : S*Q Z s=sn Z s) (v : J*Q Z s=jn Z s)
    (c : C*Q Z s=cn Z s) (h : H*Q Z s=hn Z s) (nz : hn Z s≠0)
    (oj : 0<J → 6≤J) (ob : 0<C-281*H → 3≤C-281*H) :
    s<600*Z ∧ ((100000000≤Z ∨ 31000000≤Z ∧ Z≤s) → 8000000≤s → s^2<16*Z) ∧
    (120000≤s → 120*s≤Z → s^2<16*Z) ∧
    (s≤4000 → Z<409600000000) ∧ (4000≤s → Z<40000*s) ∧ (20000≤s → Z<10000*s) ∧
    (100000≤s → Z<8000*s) := by
  have q : 0<Q Z s := by
    have t : 0<s := by omega
    have z : 0<Z-1 := by omega
    have y : 0<Z := by omega
    unfold Q
    positivity
  have w : (C-281*H)*Q Z s=bn Z s := by linarith only [c,h,subtract Z s]
  have k := smaller high lo (ceiling_3520 high u v) v oj
  have f (t : 120000≤s) (b : 120*s≤Z) : s^2<16*Z := by
    by_contra! a
    obtain ⟨l,r⟩ := far high t a b
    exact nz (zero q h l r)
  refine ⟨k,?_,f,fun t => lt_of_not_ge (fun g => small g lo t rfl q w),
    fun p => medium p rfl q w ob,fun p => large p rfl q w ob,fun p => largest p rfl q w ob⟩
  intro g t
  rcases le_total Z (120*s) with a|a
  · obtain ⟨l,r⟩ := narrow g t a k
    exact (nonzero high (by omega) h (zero q c l r)).elim
  exact f (by omega) a

#print axioms ranges
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
