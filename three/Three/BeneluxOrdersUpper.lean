import Three.BeneluxOrdersCompare

/-!
# Localization of small values of the upper form

At orders with 2^k > 4 T, a value of absolute size at most T
forces an even second order and a narrow one-sided interval for W/Z.
The only exception is exact dependence in the second column.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

variable {a b n k T : ℕ}

private theorem upper_product (hb : 0 < b) :
    (upper_form a b n k : ℝ) =
      raw a b n k * ((den a b n k:ℝ)*den (a+1) (b+1) n k) -
      2^k * (raw (a+1) (b+1) n k * (den a b n k*den (a+1) (b+1) n k:ℝ)) +
      (-2)^k * (den a b n k*den (a+1) (b+1) n k:ℝ) := by
  rw [upper_eq hb]
  ring

private theorem support (hb : 0 < b) (ne : (a+1)^(n+(k+1)) ≠ (b+1)^n) :
    let p : ℝ := (den a b n k:ℝ) * den (a+1) (b+1) n k
    let u := raw (a+1) (b+1) n k
    u*p + 1 ≤ p ∨ p + 1 ≤ u*p := by
  let w := low ((a+1)^(n+(k+1))) ((b+1)^n)
  let z := den (a+1) (b+1) n k
  let v := den a b n k
  have neq : w ≠ z := by
    intro e
    apply ne
    exact (low_mul _ _).symm.trans ((congrArg ((Nat.gcd _ _) * ·) e).trans (high_mul _ _))
  have h : w*v + 1 ≤ v*z ∨ v*z + 1 ≤ w*v := by
    have hv : 0 < v := den_pos hb
    rw [mul_comm w]
    rcases neq.lt_or_gt with l|l
    · exact Or.inl (Nat.mul_lt_mul_of_pos_left l hv)
    · exact Or.inr (Nat.mul_lt_mul_of_pos_left l hv)
  have e : raw (a+1) (b+1) n k * ((v:ℝ)*z) = w*v := by
    rw [mul_comm (v:ℝ),←mul_assoc]
    exact congrArg (· * (v:ℝ)) (raw_mul (Nat.succ_pos b))
  change raw (a+1) (b+1) n k * ((v:ℝ)*z) + 1 ≤ v*z ∨
    (v:ℝ)*z + 1 ≤ raw (a+1) (b+1) n k * ((v:ℝ)*z)
  rw [e]
  exact_mod_cast h

/-- Conditions on the two ratios at a large successful upper test. -/
structure Peak (a b n k : ℕ) : Prop where
  even : Even k
  above : 1 < raw (a+1) (b+1) n k
  close : (2:ℝ)^k * (raw (a+1) (b+1) n k - 1) < 2
  left : 2 * raw a b n k < 3 * (2:ℝ)^k * (raw (a+1) (b+1) n k - 1)
  right : 3 * (2:ℝ)^k * (raw (a+1) (b+1) n k - 1) < 4 * raw a b n k

theorem upper_peak (ha : 0 < a) (lt : a < b)
    (ne : (a+1)^(n+(k+1)) ≠ (b+1)^n)
    (small : (upper_form a b n k).natAbs ≤ T) (large : 4*(T+1) ≤ 2^k) :
    Peak a b n k := by
  let p : ℝ := (den a b n k:ℝ) * den (a+1) (b+1) n k
  let u := raw a b n k
  let w := raw (a+1) (b+1) n k
  have hb := ha.trans lt
  have hp : 1 ≤ p := by
    have h := Nat.mul_pos (den_pos (a:=a) (n:=n) (k:=k) hb)
      (den_pos (a:=a+1) (n:=n) (k:=k) (Nat.succ_pos b))
    unfold p
    exact_mod_cast h
  have pp : 0 < p := by linarith
  have hu : 0 < u := by unfold u raw; positivity
  have uw : u < w := raw_lt lt
  have h₂ : 4*((T:ℝ)+1) ≤ 2^k := by exact_mod_cast large
  have hs : |(upper_form a b n k : ℝ)| ≤ T := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast small
  rw [upper_product hb] at hs
  change |u*p - 2^k*(w*p) + (-2)^k*p| ≤ (T:ℝ) at hs
  have h4 : (4:ℝ) ≤ 2^k := by linarith only [h₂,Nat.cast_nonneg (α:=ℝ) T]
  have even : Even k := by
    rcases Nat.even_or_odd k with e|e
    · exact e
    rw [e.neg_pow] at hs
    have hs' := (abs_le.mp hs).1
    have f := mul_lt_mul_of_pos_right uw pp
    have g := mul_le_mul_of_nonneg_right h4 (show 0 ≤ w*p by exact mul_nonneg (hu.le.trans uw.le) pp.le)
    have h := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 2^k by positivity)
    exfalso
    linarith only [hs',h₂,h4,h,f,g,mul_pos hu pp]
  rw [even.neg_pow] at hs
  obtain ⟨h₁,h₃⟩ := abs_le.mp hs
  have f : p + 1 ≤ w*p := by
    rcases support (a:=a) (n:=n) (k:=k) hb ne with f|f
    · change w*p + 1 ≤ p at f
      have g := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^k by positivity)
      exfalso
      linarith only [g,h₂,h4,h₃,mul_pos hu pp]
    exact f
  have f' := mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 2^k by positivity)
  have b₁ : 1 < w := by
    apply lt_of_mul_lt_mul_right _ pp.le
    linarith only [f]
  have l : 2*u < 3 * 2^k * (w-1) := by
    apply lt_of_mul_lt_mul_right _ pp.le
    linarith only [f',h₂,h₃,show 0 ≤ (T:ℝ) by positivity]
  have r : 3 * 2^k * (w-1) < 4*u := by
    apply lt_of_mul_lt_mul_right _ pp.le
    linarith only [f',h₂,h₃,h₁,show 0 ≤ (T:ℝ) by positivity]
  refine ⟨even,b₁,?_,l,r⟩
  change (2:ℝ)^k * (w-1) < 2
  linarith only [r,uw,mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr b₁.le)]

#print axioms upper_peak
end ErdosWoods.Three.Benelux.Reduced.Orders
