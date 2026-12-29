import Three.BeneluxDiscriminant

/-!
# Successive cancellations in the cubic discriminant

Subtract the nearby square root to get u. Removing the leading term from
4tu gives v. A further cancellation between 8u² and (9n+16200)v gives w.
All three variables are integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.CubicCaps

/-- Three exact identities for the successive remainders. -/
theorem successive {n t k : ℤ}
    (hk : k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27)) :
    ∃ u v w : ℤ, w = 8*u^2+(9*n+16200)*v ∧ v = 4*t*u-3*n*(n-288) ∧
      u * (k+t*(2*t^2+3*n+54)) = 3*n*(n-288)*t^2 + n^2*(4*n-27) ∧
      (2*t^2+3*n+54)*v + 2*u^2 = n*(46656+2376*n-n^2) ∧
      (8*t^2+9*n+16200)*w = 158630400*n^2 + 3023308800*n +
        4*v^2 + (258940800+88344*n-3*n^2)*v := by
  let u := k-t*(2*t^2+3*n+54)
  let v := 4*t*u-3*n*(n-288)
  let w := 8*u^2+(9*n+16200)*v
  have h₁ : u * (k+t*(2*t^2+3*n+54)) = 3*n*(n-288)*t^2 + n^2*(4*n-27) := by
    unfold u
    nlinarith only [hk]
  have h₂ : (2*t^2+3*n+54)*v + 2*u^2 = n*(46656+2376*n-n^2) := by
    unfold v u
    nlinarith only [hk]
  refine ⟨u,v,w,rfl,rfl,h₁,h₂,?_⟩
  have h₃ : (v+3*n*(n-288))^2 = 16*t^2*u^2 := by unfold v; ring
  unfold w
  nlinarith only [h₃, congrArg (· * (9*n+16200)) h₂]

/-- If t ≥ 10n, the first remainder has absolute value less than 2n. -/
theorem bound_u {n t k u : ℤ} (hn : 32 ≤ n) (ht : 10*n ≤ t) (hk : 0 ≤ k)
    (eq : u * (k+t*(2*t^2+3*n+54)) = 3*n*(n-288)*t^2 + n^2*(4*n-27)) :
    u^2 ≤ 4*n^2 := by
  have N : 0 < n := by omega
  have T : 0 < t := by omega
  have big : n ≤ t^2 := by nlinarith only [ht, N, T]
  have low : 2*t^3 ≤ k+t*(2*t^2+3*n+54) := by
    nlinarith only [hk, T, mul_pos T N]
  have p : 0 ≤ k+t*(2*t^2+3*n+54) := by
    nlinarith only [low,pow_pos T 3]
  have pos : 0 < n^2*t^2 := by positivity
  have lt : 30*n^2*t^2 < 2*n*(k+t*(2*t^2+3*n+54)) := by
    nlinarith only [pos,mul_le_mul_of_nonneg_left low N.le,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ n*t^2 by positivity)]
  have up : 3*n*(n-288)*t^2 + n^2*(4*n-27) ≤ 30*n^2*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left big (sq_nonneg n), sq_nonneg n,
      mul_pos N (pow_pos T 2),pos]
  have down : -(30*n^2*t^2) ≤ 3*n*(n-288)*t^2 + n^2*(4*n-27) := by
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ n*t^2 by positivity),
      mul_le_mul_of_nonneg_left hn (sq_nonneg n),pos,sq_nonneg n]
  have a : u ≤ 2*n := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_right h.le p,eq,up,lt]
  have b : -2*n ≤ u := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_right h.le p,eq,down,lt]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

/-- Keep the factor t² on the left to use the bound twice. -/
theorem bound_v {n t u v : ℤ} (hn : 32 ≤ n) (ht : 10*n ≤ t)
    (hu : u^2 ≤ 4*n^2)
    (eq : (2*t^2+3*n+54)*v + 2*u^2 = n*(46656+2376*n-n^2)) :
    -n ≤ v ∧ v ≤ n ∧ -n^3 ≤ 2*t^2*v := by
  have N : 0 < n := by omega
  have sq : 100*n^2 ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+10*n by omega)]
  have non : 0 ≤ 2*t^2+3*n+54 := by nlinarith only [sq_nonneg t,N]
  have low : -n^3 ≤ (2*t^2+3*n+54)*v := by
    nlinarith only [eq,hu,sq_nonneg n,N]
  have left : -n ≤ v := by
    by_contra! h
    nlinarith only [low,mul_le_mul_of_nonneg_left h.le non, mul_le_mul_of_nonneg_right sq N.le,
      pow_pos N 3, sq_nonneg n, N]
  have right : v ≤ n := by
    by_contra! h
    nlinarith only [eq,mul_le_mul_of_nonneg_left h.le non, mul_le_mul_of_nonneg_right sq N.le,
      mul_le_mul_of_nonneg_left hn (sq_nonneg n),mul_le_mul_of_nonneg_left hn N.le,
      sq_nonneg u,N]
  refine ⟨left,right,?_⟩
  by_cases h : v ≤ 0
  · nlinarith only [low,mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ 3*n+54) h]
  · nlinarith only [mul_nonneg (sq_nonneg t) (le_of_not_ge h),pow_pos N 3]

private theorem bound_w {n t v w : ℤ} (hn : 32 ≤ n) (lo : -n ≤ v)
    (hi : v ≤ n) (cap : v ≤ 3000)
    (eq : (8*t^2+9*n+16200)*w = 158630400*n^2 + 3023308800*n +
        4*v^2 + (258940800+88344*n-3*n^2)*v) :
    8*t^2 + 3*n^2*v ≤ 262000000*n^2 := by
  have N : 0 < n := by omega
  have C : 0 ≤ 258940800+88344*n := by omega
  have P : 0 < (8*t^2+9*n+16200)*w := by
    nlinarith only [eq,mul_le_mul_of_nonneg_left lo C,
      mul_le_mul_of_nonneg_left cap (sq_nonneg n),N,sq_nonneg n,sq_nonneg v]
  have big : 1 ≤ w := by
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by nlinarith only [sq_nonneg t,N] : 0 ≤ 8*t^2+9*n+16200) (by omega : w ≤ 0))) P
  have sq : v^2 ≤ n^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ n+v by omega)]
  nlinarith only [eq,mul_le_mul_of_nonneg_left big
      (by nlinarith only [sq_nonneg t,N] : 0 ≤ 8*t^2+9*n+16200),
    mul_le_mul_of_nonneg_left hi C,sq,mul_le_mul_of_nonneg_right hn N.le,N]

/-- The second remainder cannot vanish for t > 44n.
This gives a smaller constant at moderate heights. -/
theorem short_gap {n t k : ℤ} (hn : 32 ≤ n) (hk : 0 ≤ k)
    (eq : k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27)) :
    t ≤ 44*n ∨ 2*t^2 ≤ n^3 := by
  obtain ⟨u,v,w,_,r,hu,hv,hw⟩ := successive eq
  by_cases small : t ≤ 44*n
  · exact Or.inl small
  right
  have N : 0 < n := by omega
  have T : 10*n ≤ t := by omega
  have U := bound_u hn T hk hu
  have pos : 0 < 2*t^2+3*n+54 := by nlinarith only [sq_nonneg t,N]
  rcases lt_trichotomy v 0 with neg | zero | plus
  · have bd := (bound_v hn T U hv).2.2
    nlinarith only [bd,mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (sq_nonneg t)]
  · rw [zero,mul_zero,zero_add] at hv
    have B : n ≤ 2395 := by
      by_contra! h
      have neg : 46656+2376*n-n^2 < 0 := by
        nlinarith only [mul_nonneg (show 0 ≤ n-2396 by omega) (show 0 ≤ n+20 by omega)]
      nlinarith only [hv,sq_nonneg u,mul_neg_of_pos_of_neg N neg]
    have main : 1150*n ≤ 2*u^2 := by
      have p : 1150 ≤ 46656+2376*n-n^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 2395-n by omega) (show 0 ≤ n+19 by omega)]
      nlinarith only [hv,mul_le_mul_of_nonneg_left p N.le]
    have h : -n ≤ 4*u ∧ 4*u ≤ n := by
      have hi := mul_le_mul_of_nonneg_left hn N.le
      have big := mul_lt_mul_of_pos_left (lt_of_not_ge small) N
      constructor
      · by_contra! bad
        nlinarith only [mul_lt_mul_of_pos_left bad (show 0 < t by omega),r,zero,
          hi,big,sq_nonneg n]
      · by_contra! bad
        nlinarith only [mul_lt_mul_of_pos_left bad (show 0 < t by omega),r,zero,
          N,big,sq_nonneg n]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1),
      main,mul_le_mul_of_nonneg_right B N.le,N]
  · have big := mul_pos (sub_pos.mpr (lt_of_not_ge small)) (by omega : 0 < t+44*n)
    nlinarith only [big,hv,mul_le_mul_of_nonneg_left (by omega : 1 ≤ v) pos.le,
      sq_nonneg u,mul_le_mul_of_nonneg_right hn N.le, pow_pos N 3, sq_nonneg n, N]

/-- An integer square of this shape forces one of two bounds on t.
The constant in the first alternative absorbs the lower degree terms. -/
theorem square_gap {n t k : ℤ} (hn : 32 ≤ n) (hk : 0 ≤ k)
    (eq : k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27)) :
    t ≤ 6400*n ∨ t^4 < n^5 := by
  obtain ⟨u,v,w,_,_,hu,hv,hw⟩ := successive eq
  by_cases small : t ≤ 6400*n
  · exact Or.inl small
  right
  have T : 10*n ≤ t := by omega
  obtain ⟨lo,hi,d⟩ := bound_v hn T (bound_u hn T hk hu) hv
  have cap : v ≤ 3000 := by
    by_contra! h
    have L : 3000 ≤ n := by omega
    have p : 46656+2376*n-n^2 < 0 := by nlinarith only [L]
    have q : 0 ≤ 2*t^2+3*n+54 := by nlinarith only [sq_nonneg t,hn]
    nlinarith only [hv,mul_nonneg q (by omega : 0 ≤ v),sq_nonneg u,
      mul_neg_of_pos_of_neg (by omega : 0 < n) p]
  have b := bound_w hn lo hi cap hw
  have large : 40960000*n^2 < t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (lt_of_not_ge small))
      (by omega : 0 < t+6400*n),sq_nonneg n]
  nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg t),
    mul_le_mul_of_nonneg_right d (sq_nonneg n),
    mul_lt_mul_of_pos_right large (pow_pos (by omega : 0 < t) 2)]

#print axioms successive
#print axioms short_gap
#print axioms square_gap
end ErdosWoods.Three.Benelux.CubicCaps
