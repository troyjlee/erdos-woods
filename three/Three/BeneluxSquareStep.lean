import Three.BeneluxSquareCube

/-!
# A second integral step for a square and a cube

The square column is X < Y, k = X²/Y. Write e = ±1 for the position of
the cube column relative to it. The integer
M = ((3k−e)Y−(k−3e)X)/(Y+e) is a multiple of gcd(X,Y).
Consequently E = M²/Y and Z = MX/Y are integers. The identity

  (81k−27e−9Z−E−27M)(27Y−9X−M) = E(18X+M)+e(756M−1944X)

gives a second estimate. For large ratios the right side cannot vanish
and its absolute value must reach 27Y−9X−M. This improves the exponent
from 4/3 to 5/4 without assuming either prime support equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.SquareStep

/-- The common coefficients needed for both orientations. -/
private theorem parameters {x y k M : ℕ}
    (sq : x^2 = y*k) (div : Nat.gcd x y ∣ M) :
    ∃ E Z : ℕ, y*E = M^2 ∧ y*Z = M*x := by
  have h : y ∣ (Nat.gcd x y)^2 := by
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  have hE := h.trans (pow_dvd_pow_of_dvd div 2)
  have hZ := h.trans (by rw [pow_two]; exact Nat.mul_dvd_mul div (Nat.gcd_dvd_left x y)
    : (Nat.gcd x y)^2 ∣ M*x)
  exact ⟨_, _, Nat.mul_div_cancel' hE, Nat.mul_div_cancel' hZ⟩

private theorem congruent {u v a b N : ℕ} (eq : u*N+a = v*N+b)
    (ha : a < N) (hb : b < N) : a = b := by
  have h := congrArg (fun t => t % N) eq
  simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

/-- The exceptional zero on the right of the second identity would force
E < 108 and hence X < 48 M. -/
private theorem nonzero {x M E : ℕ} (pm : 0 < M) (small : 48*M < x) :
    1944*x ≠ E*(18*x+M)+756*M := by
  intro h
  by_cases low : E ≤ 107
  · nlinarith only [h, Nat.mul_le_mul_right (18*x+M) low, small]
  have hE : 108 ≤ E := by omega
  have := Nat.mul_le_mul_right (18*x+M) hE
  have M0 : M = 0 := by omega
  omega

private theorem first_balance {x y M k E Z N : ℕ} (hy : 0 < y)
    (sq : x^2 = y*k) (hE : y*E = M^2) (hZ : y*Z = M*x)
    (hN : N + (9*x+M) = 27*y)
    (rel : (y+1)*M+y+k*x = 3*(k*y+x)) :
    (81*k)*N + 1944*x = (27+9*Z+E+27*M)*N + (E*(18*x+M)+756*M) := by
  apply Nat.eq_of_mul_eq_mul_left hy
  nlinarith only [congrArg (fun t => 729*y*t) rel,
    congrArg (fun t => 81*M*t) sq,
    congrArg (fun t => (N+18*x+M)*t) hE, congrArg (fun t => 9*N*t) hZ,
    congrArg (fun t => 81*k*y*t) hN, congrArg (fun t => (27*y+9*M*x+M^2+27*M*y)*t) hN]

private theorem second_balance {x y M k E Z N : ℕ} (hy : 0 < y)
    (sq : x^2 = y*k) (hE : y*E = M^2) (hZ : y*Z = M*x)
    (hN : N + (9*x+M) = 27*y)
    (rel : y*M+(k+3)*x = (3*k+1)*y+M) :
    (81*k+27)*N + 756*M = (9*Z+E+27*M)*N + (E*(18*x+M)+1944*x) := by
  apply Nat.eq_of_mul_eq_mul_left hy
  nlinarith only [congrArg (fun t => 729*y*t) rel,
    congrArg (fun t => 81*M*t) sq,
    congrArg (fun t => (N+18*x+M)*t) hE, congrArg (fun t => 9*N*t) hZ,
    congrArg (fun t => (81*k*y+27*y)*t) hN, congrArg (fun t => (9*M*x+M^2+27*M*y)*t) hN]

theorem wide {x y M k : ℕ} (hx : 0 < x) (large : 150*x ≤ y)
    (sq : x^2 = y*k) (div : Nat.gcd x y ∣ M)
    (rel : (y+1)*M+y+k*x = 3*(k*y+x) ∨ y*M+(k+3)*x = (3*k+1)*y+M) :
    y^4 ≤ 18*x^5 := by
  have hy : 0 < y := by omega
  have hk : 0 < k := Nat.pos_of_dvd_of_pos
    (show k ∣ x^2 by rw [sq]; exact dvd_mul_left _ _) (Nat.pow_pos hx)
  have big : 150 ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ hx
    nlinarith only [sq,large,Nat.mul_le_mul_left y hk]
  have pm : 0 < M := by
    by_contra! h
    rw [show M=0 by omega] at rel
    have pay := Nat.mul_le_mul_left k large
    have room := Nat.mul_le_mul_right y hk
    rcases rel with rel|rel <;> nlinarith only [rel,pay,room,large,hx]
  have top : M ≤ 3*k := by
    by_contra! high
    rcases rel with h | h
    · have lim := Nat.mul_le_mul_left (y+1) (show 3*k+1 ≤ M by omega)
      nlinarith only [lim,h,large,hx,Nat.zero_le (k*x),hk]
    · have lim := Nat.mul_le_mul_left (y-1) (show 3*k+1 ≤ M by omega)
      obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y from hy)
      rw [hq,Nat.add_sub_cancel_left] at lim
      rw [hq] at h
      nlinarith only [lim,h,big,Nat.mul_le_mul_left k big,hk]
  have small : 48*M < x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    nlinarith only [sq,Nat.mul_le_mul_right x top,Nat.mul_le_mul_right k large,
      Nat.mul_pos hk hx]
  obtain ⟨E,Z,hE,hZ⟩ := parameters sq div
  let N := 27*y-(9*x+M)
  have hN : N+(9*x+M) = 27*y := by unfold N; omega
  have step : y ≤ 2*E*x := by
    by_contra! low
    have slim := Nat.mul_le_mul_left E small.le
    rcases rel with h | h
    · have eq := first_balance hy sq hE hZ hN h
      exact nonzero pm small (congruent eq (by omega) (by nlinarith only [low,slim,large,hN,small,hx]))
    · have eq := second_balance hy sq hE hZ hN h
      have bad := congruent eq (by omega) (by nlinarith only [low,slim,large,hN,small,hx])
      nlinarith only [bad,small,hx,Nat.zero_le (E*(18*x+M))]
  calc
    y^4 = y^3*y := by ring
    _ ≤ y^3*(2*E*x) := Nat.mul_le_mul_left _ step
    _ = 2*y^2*(y*E)*x := by ring
    _ = 2*y^2*M^2*x := by rw [hE]
    _ ≤ 2*y^2*(3*k)^2*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top _))
    _ = 18*(y*k)^2*x := by ring
    _ = 18*x^5 := by rw [←sq]; ring

theorem first_parameters {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (square : y ∣ x^2) (cube : y+1 ∣ (x+1)^3) :
    ∃ k M : ℕ, x^2 = y*k ∧ x.gcd y ∣ M ∧ (y+1)*M+y+k*x = 3*(k*y+x) := by
  obtain ⟨k,sq⟩ := square
  have pk : 0 < k := Nat.pos_of_dvd_of_pos
    (show k ∣ x^2 by rw [sq]; exact dvd_mul_left _ _) (Nat.pow_pos hx)
  have non : y + k*x ≤ 3*(k*y+x) := by
    nlinarith only [Nat.mul_le_mul_left k lt.le, Nat.mul_le_mul_right y pk]
  let N := 3*(k*y+x) - (y+k*x)
  have eq : N + y + k*x = 3*(k*y+x) := by rw [add_assoc]; exact Nat.sub_add_cancel non
  have h : N + (y+1)*(k*x+1) = (x+1)^3 := by
    nlinarith only [sq,eq,congrArg (· * x) sq]
  have dv : y+1 ∣ N := (Nat.dvd_add_iff_left (dvd_mul_right _ (k*x+1))).mpr (h.symm ▸ cube)
  have g : x.gcd y ∣ N := by
    have gx := Nat.gcd_dvd_left x y
    have gy := Nat.gcd_dvd_right x y
    apply (Nat.dvd_add_iff_left gy).mpr
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right gx k)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right gy k) gx) _
  obtain ⟨M,w⟩ := dv
  rw [w] at g eq
  exact ⟨k,M,sq,(Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x y)
    (show y.Coprime (y+1) by simp)).dvd_of_dvd_mul_left g,eq⟩

theorem second_parameters {a b : ℕ} (lt : a < b)
    (cube : b ∣ a^3) (square : b+1 ∣ (a+1)^2) :
    ∃ k M : ℕ, (a+1)^2 = (b+1)*k ∧ (a+1).gcd (b+1) ∣ M ∧
      (b+1)*M+(k+3)*(a+1) = (3*k+1)*(b+1)+M := by
  obtain ⟨k,sq⟩ := square
  have non : (k+3)*(a+1) ≤ (3*k+1)*(b+1) := by
    nlinarith only [sq, Nat.mul_le_mul_left k (show a+1 ≤ b+1 by omega),
      show a+1 ≤ b+1 by omega, Nat.zero_le (a^2), Nat.zero_le a]
  let N := (3*k+1)*(b+1) - (k+3)*(a+1)
  have eq : N + (k+3)*(a+1) = (3*k+1)*(b+1) := Nat.sub_add_cancel non
  have h : N + a^3 = b*(k*(a+1)+1) := by
    nlinarith only [sq, eq, congrArg (· * a) sq]
  have dv : b ∣ N := (Nat.dvd_add_iff_left cube).mpr (h.symm ▸ dvd_mul_right _ _)
  have g : (a+1).gcd (b+1) ∣ N := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) (k+3))).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  obtain ⟨M,w⟩ := dv
  rw [w] at g eq
  exact ⟨k,M,sq,(Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right (a+1) (b+1))
    (show (b+1).Coprime b by simp)).dvd_of_dvd_mul_left g,by nlinarith only [eq]⟩

private theorem combine {x y : ℕ} (hy : 1000000000 ≤ y)
    (h : 150*x ≤ y → y^4 ≤ 18*x^5) : y^4 < 76*x^5 := by
  by_cases big : 150*x ≤ y
  · have := h big
    have pos := Nat.pow_pos (by omega : 0 < y) (n:=4)
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=1000000000)
  calc 1000000000*y^4 ≤ y*y^4 := Nat.mul_le_mul_right _ hy
       _ = y^5 := by ring
       _ < (150*x)^5 := Nat.pow_lt_pow_left (by omega) (by decide)
       _ ≤ 1000000000*(76*x^5) := by nlinarith only [Nat.zero_le (x^5)]

theorem first {a b : ℕ} (ha : 0 < a) (lt : a < b) (high : 1000000000 ≤ b)
    (left : b ∣ a^2) (right : b+1 ∣ (a+1)^3) : b^4 < 76*a^5 := by
  obtain ⟨_,_,sq,div,rel⟩ := first_parameters ha lt left right
  exact combine high (fun large => wide ha large sq div (.inl rel))

theorem second {a b : ℕ} (lt : a < b) (high : 1000000000 ≤ b+1)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^2) : (b+1)^4 < 76*(a+1)^5 := by
  obtain ⟨_,_,sq,div,rel⟩ := second_parameters lt left right
  exact combine high (fun large => wide (by omega) large sq div (.inr rel))

#print axioms first
#print axioms second

end ErdosWoods.Three.Benelux.SquareStep
