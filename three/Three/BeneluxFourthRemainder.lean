import Three.BeneluxCancellation

/-!
# A fourth integer from the cubic discriminant

Use r = −v in the range t > 2000000n. Forming an integer j from w, r²
and r cancels the two highest powers of n. If j vanishes, the equation
for w forces w = 7011556992000. The lower order terms then rule it out.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.CubicCaps

private theorem fourth {n t u r w : ℤ}
    (e : w = 8*u^2-(9*n+16200)*r)
    (f : 2*u^2-(2*t^2+3*n+54)*r = n*(46656+2376*n-n^2))
    (g : (8*t^2+9*n+16200)*w = 158630400*n^2 + 3023308800*n +
        4*r^2 - (258940800+88344*n-3*n^2)*r) :
    ∃ j : ℤ, j = 4*(n+27072)*w - 3*r^2 - 158630400*r ∧
      (8*t^2+9*n+16200)*j =
        18697485312000*n^2 + 356992303104000*n -
        (11553580800*n+33145542144000)*r + (336600-2*n)*r^2 -
        (3*r+158630400)*w := by
  refine ⟨_,rfl,?_⟩
  have h : (8*t^2+9*n+16200)*r =
      w - 4*n*(46656+2376*n-n^2) + (6*n+32184)*r := by nlinarith only [e,f]
  nlinarith only [congrArg (· * (4*(n+27072))) g,congrArg (· * (3*r+158630400)) h]

private theorem no_zero {n r w : ℤ} (hn : 100000000000000000000 ≤ n)
    (hr : 1 ≤ r) (small : 1000000000000*r ≤ n) (pw : 1 ≤ w) (le : w ≤ r)
    (a : 0 = 4*(n+27072)*w - 3*r^2 - 158630400*r)
    (b : 0 = 18697485312000*n^2 + 356992303104000*n -
        (11553580800*n+33145542144000)*r + (336600-2*n)*r^2 -
        (3*r+158630400)*w) : False := by
  have N : 0 < n := by omega
  have h : (56092455936000-8*w)*n^2 + 1070976909312000*n +
      (1129824*n+35973849600)*w = (34343481600*n+152831619072000+9*w)*r := by
    nlinarith only [b,congrArg (· * (336600-2*n)) a]
  have upper : (34343481600*n+152831619072000+9*w)*r < n^2 := by
    have q : 34343481600*n+152831619072000+9*w < 1000000000000*n := by omega
    nlinarith only [mul_lt_mul_of_pos_right q (by omega : 0 < r),
      mul_le_mul_of_nonneg_right small N.le]
  have lower : 1070976909312000*n + (1129824*n+35973849600)*w < n^2 := by
    have q : 1129824*n+35973849600 ≤ 500000000000*n := by omega
    nlinarith only [mul_le_mul_of_nonneg_right q (by omega : 0 ≤ w),
      mul_le_mul_of_nonneg_right (show 1000000000000*w ≤ n by omega) N.le,
      mul_le_mul_of_nonneg_right hn N.le,N]
  have exact_w : w = 7011556992000 := by
    rcases lt_trichotomy w 7011556992000 with L|L|L
    · nlinarith only [h,upper,mul_le_mul_of_nonneg_right
        (show w ≤ 7011556991999 by omega) (sq_nonneg n),N,pw,
        mul_pos N (by omega : 0 < w),sq_nonneg n]
    · exact L
    · nlinarith only [h,lower,mul_le_mul_of_nonneg_right
        (show 7011556992001 ≤ w by omega) (sq_nonneg n),sq_nonneg n,
        mul_pos (by omega : 0 < 34343481600*n+152831619072000+9*w) (by omega : 0 < r)]
  rw [exact_w] at h le
  nlinarith only [h,le,mul_le_mul_of_nonneg_left le N.le,hn]

private theorem sizes {n t r w : ℤ} (hn : 100000000000000000000 ≤ n)
    (ht : 4000000000000*n^2 ≤ t^2) (hr : 1 ≤ r) (d : 2*t^2*r ≤ n^3)
    (g : (8*t^2+9*n+16200)*w = 158630400*n^2 + 3023308800*n +
        4*r^2 - (258940800+88344*n-3*n^2)*r) :
    1000000000000*r ≤ n ∧ 1 ≤ w ∧ w ≤ r := by
  have N : 0 < n := by omega
  have R : 0 < r := by omega
  have small : 1000000000000*r ≤ n := by
    by_contra! h
    nlinarith only [d,mul_le_mul_of_nonneg_right ht R.le,
      mul_lt_mul_of_pos_right h (pow_pos N 2),pow_pos N 3]
  have c : 0 ≤ 8*t^2+9*n+16200 := by nlinarith only [sq_nonneg t,N]
  refine ⟨small,?_,?_⟩
  · have p : 258940800+88344*n-3*n^2 < 0 := by
      nlinarith only [hn,mul_le_mul_of_nonneg_right hn N.le]
    by_contra! h
    nlinarith only [g,mul_nonpos_of_nonneg_of_nonpos c (by omega : w ≤ 0),
      sq_nonneg n,sq_nonneg r,N,mul_neg_of_neg_of_pos p R]
  · by_contra! h
    have sq : r^2 ≤ n^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ n-r by omega) (show 0 ≤ n+r by omega)]
    nlinarith only [g,mul_le_mul_of_nonneg_left h.le c,
      mul_le_mul_of_nonneg_right ht R.le, mul_le_mul_of_nonneg_left hr (sq_nonneg n),
      mul_le_mul_of_nonneg_right hn N.le,N,sq,mul_pos N R,R]

private theorem fourth_bound {n t r w j : ℤ} (hn : 100000000000000000000 ≤ n)
    (ht : 4000000000000*n^2 ≤ t^2) (hr : 1 ≤ r) (d : 2*t^2*r ≤ n^3)
    (small : 1000000000000*r ≤ n) (pw : 1 ≤ w) (le : w ≤ r)
    (a : j = 4*(n+27072)*w - 3*r^2 - 158630400*r)
    (b : (8*t^2+9*n+16200)*j =
        18697485312000*n^2 + 356992303104000*n -
        (11553580800*n+33145542144000)*r + (336600-2*n)*r^2 -
        (3*r+158630400)*w) : 16*t^6 ≤ n^7 := by
  have N : 0 < n := by omega
  have R : 0 < r := by omega
  have P : 0 < w := by omega
  have c : 0 ≤ 8*t^2+9*n+16200 := by nlinarith only [sq_nonneg t,N]
  have h : j ≤ -1 := by
    rcases lt_trichotomy j 0 with h|h|h
    · omega
    · rw [h] at a b
      rw [mul_zero] at b
      exact (no_zero hn hr small pw le a b).elim
    · nlinarith only [b,ht,mul_le_mul_of_nonneg_left (by omega : 1 ≤ j) c,
        mul_le_mul_of_nonneg_right hn N.le,N,
        mul_pos (by omega : 0 < 11553580800*n+33145542144000) R,
        mul_nonpos_of_nonpos_of_nonneg (by omega : 336600-2*n ≤ 0) (sq_nonneg r),
        mul_pos (by omega : 0 < 3*r+158630400) P]
  have main : 4*t^2 ≤ n*r^2 := by
    have rn : r ≤ n := by omega
    have wn : w ≤ n := by omega
    nlinarith only [b,mul_le_mul_of_nonneg_left h c,
      mul_le_mul_of_nonneg_right rn N.le,mul_le_mul_of_nonneg_left wn R.le,
      rn,wn,N,sq_nonneg r,sq_nonneg n]
  nlinarith only [mul_le_mul_of_nonneg_right main (pow_nonneg (sq_nonneg t) 2),
    mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (by positivity : 0 ≤ 2*t^2*r) d) N.le]

/-- The fourth remainder restricts t to order n^(7/6). -/
theorem fourth_gap {n t k : ℤ} (hn : 32 ≤ n) (hk : 0 ≤ k)
    (eq : k^2 = (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27)) :
    t ≤ 2000000*n ∨ 16*t^6 ≤ n^7 := by
  by_cases sm : t ≤ 2000000*n
  · exact Or.inl sm
  right
  have N : 0 < n := by omega
  have ht : 4000000000000*n^2 ≤ t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (lt_of_not_ge sm)) (by omega : 0 < t+2000000*n)]
  have hi : 100000000000000000000 ≤ n := by
    have q := (square_gap hn hk eq).resolve_left (by omega)
    by_contra! low
    nlinarith only [q, mul_self_le_mul_self (by positivity : 0 ≤ 4000000000000*n^2) ht,
      mul_lt_mul_of_pos_right low (pow_pos N 4),pow_pos N 4]
  obtain ⟨u,v,w,e,_,hu,hv,hw⟩ := successive eq
  have T : 10*n ≤ t := by omega
  have d := (bound_v hn T (bound_u hn T hk hu) hv).2.2
  let r := -v
  have hr : 1 ≤ r := by
    have p : 46656+2376*n-n^2 < 0 := by
      nlinarith only [hi,mul_le_mul_of_nonneg_right hi N.le]
    by_contra! bad
    have h : 0 ≤ v := by unfold r at bad; omega
    nlinarith only [hv,mul_nonneg (by nlinarith only [sq_nonneg t,N] :
      0 ≤ 2*t^2+3*n+54) h,sq_nonneg u,mul_neg_of_pos_of_neg N p]
  have dr : 2*t^2*r ≤ n^3 := by unfold r; nlinarith only [d]
  have g : (8*t^2+9*n+16200)*w = 158630400*n^2 + 3023308800*n +
        4*r^2 - (258940800+88344*n-3*n^2)*r := by unfold r; nlinarith only [hw]
  obtain ⟨small,pw,le⟩ := sizes hi ht hr dr g
  obtain ⟨j,a,b⟩ := fourth (u := u) (by unfold r; nlinarith only [e])
    (by unfold r; nlinarith only [hv]) g
  exact fourth_bound hi ht hr dr small pw le a b

#print axioms fourth_gap
end ErdosWoods.Three.Benelux.CubicCaps
