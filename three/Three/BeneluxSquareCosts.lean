import Three.BeneluxSquarePoly

/-!
# Quantitative estimates for the two polynomial tests
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace ErdosWoods.Three.Benelux.SquareStep

private theorem plus {a b c d : ℚ} (x : |a| ≤ c) (y : |b| ≤ d) :
    |a+b| ≤ c+d := (abs_add_le a b).trans (add_le_add x y)
private theorem minus {a b c d : ℚ} (x : |a| ≤ c) (y : |b| ≤ d) :
    |a-b| ≤ c+d := (abs_sub a b).trans (add_le_add x y)
private theorem times {a b c d : ℚ} (x : |a| ≤ c) (y : |b| ≤ d) :
    |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul x y (abs_nonneg _) ((abs_nonneg a).trans x)

private theorem coefficients {z s : ℚ} (hz : |z| ≤ 1) (hs : |s| ≤ 1) :
    |pZero z s| ≤ 5000000 ∧ |rZero z s| ≤ 28000000 ∧ |rOne z s| ≤ 224000 := by
  unfold pZero rZero rOne
  refine ⟨?_,?_,?_⟩
  all_goals
    apply le_trans
    · with_reducible
        repeat' first | exact hz | exact hs | apply plus | apply minus | apply times | exact le_rfl
    · norm_num

private theorem p_one {z : ℚ} (hz : |z| ≤ 1/1000000) : |pOne z| ≤ 19009 := by
  unfold pOne
  apply le_trans
  · with_reducible
      repeat' first | exact hz | apply plus | apply minus | apply times | exact le_rfl
  · norm_num

private theorem prices {z s u : ℚ} (hz : 0 < z) (hz' : z ≤ 1/1000000)
    (hs : |s| ≤ 1) (hu : z*u^2 ≤ 1/800) :
    |z*leading z s u| ≤ 97/100 ∧ |z*trailing z s u| ≤ 40 := by
  have az : |z| ≤ 1/1000000 := (abs_of_pos hz).trans_le hz'
  have small := az.trans (show (1:ℚ)/1000000 ≤ 1 by norm_num)
  obtain ⟨a,b,c⟩ := coefficients small hs
  have au : |z*u| ≤ 36/1000000 := by
    have e := mul_le_mul hz' hu (mul_nonneg hz.le (sq_nonneg u)) (by norm_num)
    nlinarith only [e, sq_abs (z*u)]
  have au2 : |z*u^2| ≤ 1/800 := by rwa [abs_of_nonneg (mul_nonneg hz.le (sq_nonneg u))]
  have first := plus (plus (plus (times (le_refl |(248832 : ℚ)|) az)
    (times az (times az a))) (times (p_one az) au))
    (times (minus small (le_refl |(12 : ℚ)|)) au2)
  have second := plus (plus (times az b) (times c au))
    (times (minus small (le_refl |(9 : ℚ)|)) au2)
  constructor
  · rw [show z*leading z s u = 248832*z + z*(z*pZero z s)+pOne z*(z*u)+(z-12)*(z*u^2) by
      unfold leading; ring]
    exact first.trans (by norm_num)
  · rw [show z*trailing z s u = z*rZero z s + rOne z s*(z*u)+(z-9)*(z*u^2) by
      unfold trailing; ring]
    exact second.trans (by norm_num)

private theorem factor {z s : ℚ} (hz : 0 < z) (hz' : z ≤ 1/1000000)
    (hs : |s| ≤ 1) : (98:ℚ)/100 ≤ V z s^4 := by
  have h : (999:ℚ)/1000 ≤ V z s := by
    unfold V
    nlinarith only [hz, hz', mul_le_mul_of_nonneg_right (abs_le.mp hs).1 (sq_nonneg z)]
  exact le_trans (by norm_num : (98:ℚ)/100 ≤ (999/1000 : ℚ)^4)
    (pow_le_pow_left₀ (by norm_num) h 4)

/-- Finer tolerances when the two specified offsets differ by two.
Here the quadratic in u has a negative leading coefficient. -/
theorem shift_prices {z s u : ℚ} (hz : 0 < z) (tiny : z ≤ 1/2^46)
    (hs : |s| ≤ 1) (hu : z*u^2 ≤ 1/1920) :
    -(53/8192) ≤ z*leading z s u ∧ z*leading z s u ≤ 1/8192 ∧
      |z*trailing z s u| ≤ 1/100 ∧ 98/100 ≤ V z s^4 := by
  have az : |z| ≤ 1/2^46 := (abs_of_pos hz).trans_le tiny
  have small := az.trans (show (1:ℚ)/2^46 ≤ 1 by norm_num)
  have micro := az.trans (show (1:ℚ)/2^46 ≤ 1/1000000 by norm_num)
  obtain ⟨a,b,c⟩ := coefficients small hs
  have au : |z*u| ≤ 1/2^28 := by
    have e := mul_le_mul tiny hu (mul_nonneg hz.le (sq_nonneg u)) (by norm_num)
    nlinarith only [e, sq_abs (z*u)]
  have au2 : |z*u^2| ≤ 1/1920 := by rwa [abs_of_nonneg (mul_nonneg hz.le (sq_nonneg u))]
  have part : |248832*z + z*(z*pZero z s) + pOne z*(z*u)| ≤ 1/8192 :=
    (plus (plus (times (le_refl |(248832:ℚ)|) az) (times az (times az a)))
      (times (p_one micro) au)).trans (by norm_num)
  have second := plus (plus (times az b) (times c au))
    (times (minus small (le_refl |(9 : ℚ)|)) au2)
  rw [show z*leading z s u = 248832*z + z*(z*pZero z s)+pOne z*(z*u)+(z-12)*(z*u^2) by
      unfold leading; ring]
  have nz : 0 ≤ z*u^2 := mul_nonneg hz.le (sq_nonneg u)
  have low : -(12/1920) ≤ (z-12)*(z*u^2) := by
    nlinarith only [mul_nonneg hz.le nz,hu]
  have up := mul_nonpos_of_nonpos_of_nonneg (show z-12 ≤ 0 by linarith only [tiny]) nz
  refine ⟨by linarith only [low,(abs_le.mp part).1], by linarith only [up,(abs_le.mp part).2],
    ?_,factor hz (by linarith only [tiny]) hs⟩
  rw [show z*trailing z s u = z*rZero z s + rOne z s*(z*u)+(z-9)*(z*u^2) by
    unfold trailing; ring]
  exact second.trans (by norm_num)

/-- A nonzero integer test costs at least one. If it vanishes, the
second test is bounded away from zero by the gap between two squares. -/
theorem forced {k M Z E : ℤ} {z s : ℚ} (hz : 0 < z) (tiny : z ≤ 1/1000000)
    (hs : |s| ≤ 1) (hk : s*k = 1) (hm : s*V z s*M = U z s)
    (hZ : (Z : ℚ) = z*M) (hE : (E : ℚ) = s*z^2*M^2) :
    1/800 < z*(z^3/s)^2 := by
  by_contra! small
  obtain ⟨lead,trail⟩ := prices hz tiny hs small
  obtain ⟨p,r⟩ := expansions hk hm hZ hE
  let P := quad k M Z E 1
  let Q := correction (delta k M Z E 1) 1
  have pc : quad (k:ℚ) M Z E 1 = (P : ℚ) := by unfold P quad; push_cast; ring
  have qc : correction (delta (k:ℚ) M Z E 1) 1 = (Q : ℚ) := by
    unfold Q delta correction; push_cast; ring
  rw [pc] at p r
  rw [qc] at r
  have f := factor hz tiny hs
  have vf : 0 ≤ V z s^4 := by positivity
  have zero : P = 0 := by
    by_contra h
    have ph : 1 ≤ |P| := by have := abs_pos.mpr h; omega
    have pf : 1 ≤ |(P:ℚ)| := by exact_mod_cast ph
    rw [←p,abs_mul,abs_of_nonneg vf] at lead
    nlinarith only [lead, mul_le_mul pf f (by norm_num) (abs_nonneg _)]
  have qh : 900 ≤ |Q| := separated _
  have qf : 900 ≤ |(Q:ℚ)| := by exact_mod_cast qh
  rw [zero, Int.cast_zero, mul_zero, zero_add, sq, mul_assoc z z, mul_assoc] at r
  have key := mul_left_cancel₀ hz.ne' r
  rw [←key,abs_mul,abs_of_nonneg vf] at trail
  nlinarith only [trail,mul_le_mul qf f (by norm_num) (abs_nonneg _)]

#print axioms forced
private theorem odd_price {z s u : ℚ} (hz : 0 < z) (tiny : z ≤ 1/2^24)
    (hs : |s| ≤ 1) (hu : z*u^2 ≤ 1/16384) : |z*leading z s u| ≤ 1/5 := by
  have az : |z| ≤ 1/2^24 := (abs_of_pos hz).trans_le tiny
  have small := az.trans (show (1:ℚ)/2^24 ≤ 1 by norm_num)
  have micro := az.trans (show (1:ℚ)/2^24 ≤ 1/1000000 by norm_num)
  obtain ⟨a,_,_⟩ := coefficients small hs
  have au : |z*u| ≤ 1/2^19 := by
    have e := mul_le_mul tiny hu (mul_nonneg hz.le (sq_nonneg u)) (by norm_num)
    nlinarith only [e, sq_abs (z*u)]
  have au2 : |z*u^2| ≤ 1/16384 := by rwa [abs_of_nonneg (mul_nonneg hz.le (sq_nonneg u))]
  have first := plus (plus (plus (times (le_refl |(248832 : ℚ)|) az)
    (times az (times az a))) (times (p_one micro) au))
    (times (minus small (le_refl |(12 : ℚ)|)) au2)
  rw [show z*leading z s u = 248832*z + z*(z*pZero z s)+pOne z*(z*u)+(z-12)*(z*u^2) by
      unfold leading; ring]
  exact first.trans (by norm_num)

private theorem separated2 (d : ℤ) : 3600 ≤ |correction d 2| := by
  unfold correction
  have split : (d+9504)^2 ≤ 9659^2 ∨ 9660^2 ≤ (d+9504)^2 := by
    by_cases upper : 9660 ≤ d+9504
    · right; nlinarith only [upper]
    by_cases lower : d+9504 ≤ -9660
    · right; nlinarith only [lower]
    have h := mul_nonneg (show 0 ≤ 9659-(d+9504) by omega)
      (show 0 ≤ 9659+(d+9504) by omega)
    left; nlinarith only [h]
  rcases split with lo|hi
  · exact le_trans (by nlinarith only [lo]) (neg_le_abs _)
  · exact le_trans (by nlinarith only [hi]) (le_abs_self _)

/-- With odd entries in the two endpoint positions every coordinate
has denominator dividing two. The first nonzero test costs at least
a quarter and the second has a gap of at least 900. -/
theorem forced2 {k M Z E : ℤ} {z s : ℚ} (hz : 0 < z) (tiny : z ≤ 1/2^24)
    (hs : |s| ≤ 1) (hk : s*(k/2:ℚ) = 1) (hm : s*V z s*(M/2:ℚ) = U z s)
    (hZ : (Z/2:ℚ) = z*(M/2:ℚ)) (hE : (E/2:ℚ) = s*z^2*(M/2:ℚ)^2) :
    1/16384 < z*(z^3/s)^2 := by
  by_contra! small
  obtain ⟨p,r⟩ := expansions hk hm hZ hE
  let P := quad k M Z E 2
  let Q := correction (delta k M Z E 2) 2
  have pc : quad (k/2:ℚ) (M/2) (Z/2) (E/2) 1 = (P:ℚ)/4 := by
    unfold P quad
    push_cast
    ring
  have qc : correction (delta (k/2:ℚ) (M/2) (Z/2) (E/2) 1) 1 = (Q:ℚ)/4 := by
    unfold Q delta correction
    push_cast
    ring
  rw [pc] at p r
  rw [qc] at r
  have micro := tiny.trans (show (1:ℚ)/2^24 ≤ 1/1000000 by norm_num)
  have f := factor hz micro hs
  have vf : 0 ≤ V z s^4 := by positivity
  have zero : P = 0 := by
    by_contra h
    have ph : 1 ≤ |P| := by have := abs_pos.mpr h; omega
    have pf : 1 ≤ |(P:ℚ)| := by exact_mod_cast ph
    have lead := odd_price hz tiny hs small
    rw [←p,abs_mul,abs_div,abs_of_nonneg vf,abs_of_pos (by norm_num : (0:ℚ)<4)] at lead
    nlinarith only [lead, mul_le_mul pf f (by norm_num) (abs_nonneg _)]
  have qh : 3600 ≤ |Q| := separated2 _
  have qf : 3600 ≤ |(Q:ℚ)| := by exact_mod_cast qh
  rw [zero,Int.cast_zero,zero_div,mul_zero,zero_add,sq,mul_assoc z z,mul_assoc] at r
  have key := mul_left_cancel₀ hz.ne' r
  have trail := (prices hz micro hs (small.trans (by norm_num : (1:ℚ)/16384 ≤ 1/800))).2
  rw [←key,abs_mul,abs_div,abs_of_nonneg vf,abs_of_pos (by norm_num : (0:ℚ)<4)] at trail
  nlinarith only [trail,mul_le_mul qf f (by norm_num) (abs_nonneg _)]

#print axioms forced2

end ErdosWoods.Three.Benelux.SquareStep
