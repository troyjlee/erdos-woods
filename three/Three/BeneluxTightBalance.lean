import Three.BeneluxTightStep

/-!
# Homogeneous square–cube balance

For a step of size D a second integral remainder gives

  (81k − 27D − 9Z − E − 27M)(27Y − 9X − M)
    = E(18X+M) + D(756M − 1944X),

with D replaced by −D in the other orientation. The argument works
up to D = 32, the shift needed to clear denominators at the endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Tight

private theorem congruent {u v a b N : ℕ} (eq : u*N+a = v*N+b)
    (ha : a < N) (hb : b < N) : a = b := by
  have h := congrArg (fun t => t % N) eq
  simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

private theorem nonzero {x M E D : ℕ} (pm : 0 < M) (small : 2000*M < x)
    (pd : 0 < D) (le : D ≤ 32) :
    1944*D*x ≠ E*(18*x+M)+756*D*M := by
  intro h
  by_cases low : E < 108*D
  · have t := Nat.mul_le_mul_left M (by omega : E+756*D ≤ 27648)
    nlinarith only [h, Nat.mul_le_mul_right x low, t, small]
  nlinarith only [h, Nat.mul_le_mul_right x (le_of_not_gt low),
    Nat.mul_pos pd pm, Nat.zero_le (E*M)]

private theorem plus_balance {x y M k E Z N D : ℕ} (hy : 0 < y)
    (sq : x^2 = y*k) (hE : y*E = M^2) (hZ : y*Z = M*x)
    (hN : N + (9*x+M) = 27*y)
    (rel : (y+D)*M+D*y+k*x = 3*(k*y+D*x)) :
    (81*k)*N + 1944*D*x = (27*D+9*Z+E+27*M)*N + (E*(18*x+M)+756*D*M) := by
  apply Nat.eq_of_mul_eq_mul_left hy
  nlinarith only [congrArg (fun t => 729*y*t) rel,
    congrArg (fun t => 81*M*t) sq,
    congrArg (fun t => (N+18*x+M)*t) hE, congrArg (fun t => 9*N*t) hZ,
    congrArg (fun t => 81*k*y*t) hN, congrArg (fun t => (27*D*y+9*M*x+M^2+27*M*y)*t) hN]

private theorem minus_balance {x y M k E Z N D : ℕ} (hy : 0 < y)
    (sq : x^2 = y*k) (hE : y*E = M^2) (hZ : y*Z = M*x)
    (hN : N + (9*x+M) = 27*y)
    (rel : y*M+(k+3*D)*x = (3*k+D)*y+D*M) :
    (81*k+27*D)*N + 756*D*M = (9*Z+E+27*M)*N + (E*(18*x+M)+1944*D*x) := by
  apply Nat.eq_of_mul_eq_mul_left hy
  nlinarith only [congrArg (fun t => 729*y*t) rel,
    congrArg (fun t => 81*M*t) sq,
    congrArg (fun t => (N+18*x+M)*t) hE, congrArg (fun t => 9*N*t) hZ,
    congrArg (fun t => (81*k*y+27*D*y)*t) hN, congrArg (fun t => (9*M*x+M^2+27*M*y)*t) hN]

theorem balance {x y M k E Z D : ℕ} (hx : 0 < x) (large : 100000*x ≤ y)
    (sq : x^2 = y*k) (hk : 1000 ≤ k) (pd : 0 < D) (le : D ≤ 32)
    (hE : y*E = M^2) (hZ : y*Z = M*x)
    (rel : (y+D)*M+D*y+k*x = 3*(k*y+D*x) ∨ y*M+(k+3*D)*x = (3*k+D)*y+D*M) :
    400*y^4 ≤ 2883*x^5 := by
  have hy : 0 < y := by omega
  have ky := Nat.mul_le_mul_right y (by omega : 30*D ≤ k)
  have thick := Nat.mul_le_mul_left k large
  have dx := Nat.mul_le_mul_right x (by omega : 30*D ≤ k)
  have pm : 0 < M := by
    by_contra! h
    rw [show M=0 by omega] at rel
    rcases rel with h|h <;> nlinarith only [h,ky,thick,dx, Nat.mul_pos (by omega : 0 < k) hx,
      Nat.zero_le (D*x), Nat.zero_le (D*y)]
  have top : 10*M ≤ 31*k := by
    apply Nat.le_of_mul_le_mul_left _ hy
    rcases rel with h | h
    · nlinarith only [h,dx,thick,Nat.zero_le (D*y),Nat.zero_le (D*M),Nat.zero_le (k*x)]
    · have hi : M ≤ 4*k := by
        have dm := Nat.mul_le_mul_right M (by omega : 10*D ≤ y)
        nlinarith only [h,dm,ky,Nat.zero_le (k*x),Nat.zero_le (D*x), Nat.zero_le (k*y),hy,
          Nat.mul_le_mul_right y hk]
      have dh := Nat.mul_le_mul_left D hi
      have dl := Nat.mul_le_mul_right k (by omega : 1000*D ≤ y)
      nlinarith only [h,dh,dl,ky,Nat.zero_le (k*x),Nat.zero_le (D*x),Nat.zero_le (k*y)]
  have small : 2000*M < x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    nlinarith only [sq,Nat.mul_le_mul_right x top,thick, Nat.mul_pos (by omega : 0 < k) hx]
  let N := 27*y-(9*x+M)
  have hN : N + (9*x+M) = 27*y := by unfold N; omega
  have step : 4*y ≤ 3*E*x := by
    by_contra! low
    have slim := Nat.mul_le_mul_left E small.le
    have dm := Nat.mul_le_mul_right M le
    have de := Nat.mul_le_mul_right x le
    rcases rel with h|h
    · have eq := plus_balance hy sq hE hZ hN h
      exact nonzero pm small pd le (congruent eq
        (by nlinarith only [de,hN,large,small,hx])
        (by nlinarith only [low,slim,dm,large,hN,small,hx]))
    · have eq := minus_balance hy sq hE hZ hN h
      have bad := congruent eq (by nlinarith only [dm,small,hx,hN,large])
        (by nlinarith only [low,slim,de,hN,large,small,hx])
      nlinarith only [bad,Nat.mul_le_mul_left D small.le, Nat.mul_pos pd hx,
        Nat.zero_le (E*(18*x+M))]
  calc
    400*y^4 = 100*y^3*(4*y) := by ring
    _ ≤ 100*y^3*(3*E*x) := Nat.mul_le_mul_left _ step
    _ = 300*y^2*(y*E)*x := by ring
    _ = 3*y^2*(10*M)^2*x := by rw [hE]; ring
    _ ≤ 3*y^2*(31*k)^2*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top _))
    _ = 2883*(y*k)^2*x := by ring
    _ = 2883*x^5 := by rw [←sq]; ring

#print axioms balance
end ErdosWoods.Three.Benelux.Tight
