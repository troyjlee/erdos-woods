import Match.RepeatedCofactorWindow

/-! # The square class of the gap multiplier -/

set_option autoImplicit false
namespace ErdosWoods.Three

/-- For any sufficiently small gap multiplier, the product of the
multiplier and twice the centre quotient is strictly between squares. -/
theorem match_multiplier_nonsquare {x y s V : ℕ} (lt : x < y)
    (v : y+1=(x+1)*V) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (lo : 2<s) (hi : s≤x+1) : ¬IsSquare (2*s*V) := by
  have eq := Excess.form lt v lo.le gap
  have diff : 2*s*V+s*(s-2)=(s*(x+1))^2 := by
    nlinarith only [congrArg (s*·) eq]
  have pos : 0<s*(s-2) := Nat.mul_pos (by omega) (by omega)
  have le : s*(s-2)≤s*(x+1) := Nat.mul_le_mul_left s (by omega)
  rintro ⟨w,hw⟩
  rw [hw,←sq] at diff
  have ws : w<s*(x+1) := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have a := Nat.mul_le_mul_right (s*(x+1)) (show w+1≤s*(x+1) from ws)
  have b := Nat.mul_le_mul_left w ws.le
  have vp : 0<V := Nat.pos_of_mul_pos_left (show 0<(x+1)*V by rw [←v]; omega)
  have wn : 0<w := Nat.pos_of_mul_pos_right
    (show 0<w*w by rw [←hw]; positivity)
  nlinarith only [a,b,le,diff,wn]

/-- In particular, in the remaining two-prime square window the multiplier
cannot have the square class of twice the centre quotient. -/
theorem selected_square_obstruction {x y s V p e q : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^55≤x+1)
    (hp : p.Prime) (shape : x+1=p^e*q^2)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p)
    (v : y+1=(x+1)*V) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    ¬IsSquare (2*s*V) := by
  have := (selected_square_small lt same div high hp shape sel gap).2
  have floor := (ConcentratedSupport.gap_floor lt same div gap).2
  exact match_multiplier_nonsquare lt v gap (by omega) (by omega)

/-- For a pure prime power, the parity of the power selects which
square class is excluded. -/
theorem selected_square_parity {x y s p e q j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^55≤x+1)
    (hp : p.Prime) (shape : x+1=p^e*q^2)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p)
    (v : y+1=(x+1)*p^j) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    (Even j → ¬ IsSquare (2*s)) ∧ (Odd j → ¬ IsSquare (2*s*p)) := by
  have no := selected_square_obstruction lt same div high hp shape sel v gap
  constructor
  · rintro ⟨k,rfl⟩ ⟨w,hw⟩
    apply no
    refine ⟨w*p^k,?_⟩
    rw [hw,pow_add]
    ring
  rintro ⟨k,rfl⟩ ⟨w,hw⟩
  apply no
  refine ⟨w*p^k,?_⟩
  rw [pow_succ,mul_comm 2 k,pow_mul,mul_mul_mul_comm w _ w,←hw]
  ring

#print axioms selected_square_parity
end ErdosWoods.Three
