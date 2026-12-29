import Three.BeneluxTightFilter

/-!
# Size windows for the reverse-43 search

The quotient K is close to x²/y, while L is close to x³/y. Taking
appropriate powers turns the height comparisons into restrictions on
the two quotients. Together with the cube residual identity these give
a narrow range of square quotients for each cube base.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 3300000
namespace ErdosWoods.Three.Benelux.Search43

/-- One search interval per cube base C, including the short-height alternative. -/
theorem window {C K L S : ℕ} (hc : 2 ≤ C) (id : C^256 ≤ L^2*S^3)
    (zu : L ≤ 9*C^128) (ls : L*S^12 < 2^1603 ∨ (L < 2^414 ∧ S < 2^137))
    (bounds : K^7 ≤ 2^106*L^3 ∧ L^3 ≤ 2^8*K^7 ∧ (L < 2^414 ∨ L^7 ≤ 2^11*K^16)) :
    (C ≤ 28 ∨ C^64 ≤ 2^101*K) ∧ K ≤ 2^17*C^55 := by
  constructor
  · rcases ls with high|⟨small,cheap⟩
    · have bound : C^1024 ≤ 2^1603*L^7 := by
        calc
          _ = (C^256)^4 := by rw [←pow_mul]
          _ ≤ (L^2*S^3)^4 := Nat.pow_le_pow_left id _
          _ = (L*S^12)*L^7 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ high.le
      rcases bounds.2.2 with small|tall
      · left
        by_contra! bad
        have e := ((Nat.pow_le_pow_left (by omega : 29 ≤ C) 1024).trans bound).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le _))
        exact (by decide : ¬ (29:ℕ)^1024 ≤ 2^1603*(2^414)^7) e
      right
      apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
      calc
        _ = C^1024 := by rw [←pow_mul]
        _ ≤ _ := bound
        _ ≤ 2^1603*(2^11*K^16) := Nat.mul_le_mul_left _ tall
        _ ≤ (2^101*K)^16 := by
          rw [mul_pow, ←mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
    · left
      by_contra! bad
      have e := ((Nat.pow_le_pow_left (by omega : 29 ≤ C) 256).trans id).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left small.le _) (Nat.pow_le_pow_left cheap.le _))
      exact (by decide : ¬ (29:ℕ)^256 ≤ (2^414)^2*(2^137)^3) e
  · apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    calc
      _ ≤ _ := bounds.1
      _ ≤ 2^106*(9*C^128)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zu _)
      _ = (2^106*9^3)*C^(128*3) := by rw [mul_pow,←mul_assoc,←pow_mul]
      _ ≤ (2^17)^7*C^(55*7) := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (by omega) (by decide))
      _ = _ := by rw [pow_mul C,←mul_pow]

private theorem shifted {x y i K e : ℕ} (big : 2048 ≤ x) (lt : x < y) (hi : i < 3)
    (pe : e ≤ 3) (eq : (x+i)^e = (y+i)*K) :
    63*(y*K) ≤ 64*x^e ∧ 63*x^e ≤ 64*(y*K) := by
  constructor
  · have h : (1024*(x+i))^e ≤ (1025*x)^e := Nat.pow_le_pow_left (by omega) _
    have b : 63*1025^e ≤ 64*1024^e := by interval_cases e <;> decide
    rw [mul_pow,mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (1024:ℕ)^e)
    calc
      _ = 63*(1024^e*(y*K)) := by ac_rfl
      _ ≤ 63*(1024^e*((y+i)*K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ 63*(1025^e*x^e) := by rw [←eq];exact Nat.mul_le_mul_left _ h
      _ ≤ _ := by rw [←mul_assoc,←mul_assoc,mul_comm (1024^e)];exact Nat.mul_le_mul_right _ b
  · calc
      _ ≤ 63*(x+i)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 63*(y+i)*K := by rw [eq,mul_assoc]
      _ ≤ 64*y*K := Nat.mul_le_mul_right _ (by omega)
      _ = _ := mul_assoc _ _ _

private theorem combine {u v w z : ℕ} (m n : ℕ) (cost : 64^(m+n) ≤ 2*63^(m+n))
    (a : 63*u ≤ 64*v) (b : 63*w ≤ 64*z) :
    u^m*w^n ≤ 2*(v^m*z^n) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (63:ℕ)^(m+n))
  calc
    _ = (63*u)^m*(63*w)^n := by rw [pow_add,mul_pow,mul_pow];ac_rfl
    _ ≤ (64*v)^m*(64*z)^n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)
    _ = 64^(m+n)*(v^m*z^n) := by rw [pow_add,mul_pow,mul_pow];ac_rfl
    _ ≤ _ := by rw [←mul_assoc (63^_) 2,mul_comm (63^_)];exact Nat.mul_le_mul_right _ cost

private theorem ratio {x y : ℕ} (high : 2^47 ≤ y)
    (joint : x^154680 < 2^3264000*y^123240) : x^5 ≤ 2^105*y^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 30936 ≠ 0)).mp
  calc
    _ = x^154680 := by rw [←pow_mul]
    _ ≤ _ := joint.le
    _ ≤ 2^(105*30936+47*504)*y^123240 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
    _ = (2^105)^30936*((2^47)^504*y^123240) := by
      rw [pow_add,pow_mul,pow_mul,mul_assoc]
    _ ≤ (2^105)^30936*(y^504*y^123240) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _))
    _ = _ := by rw [mul_pow (2^105),←pow_add,←pow_mul y]

/-- Necessary comparisons between the two quotients, independent of their bases. -/
theorem sizes {x y i j K L : ℕ} (hx : 0 < x) (lt : x < y) (hi : i < 3) (hj : j < 3)
    (sk : (x+i)^2=(y+i)*K) (cl : (x+j)^3=(y+j)*L) (kl : 2^47 ≤ K)
    (joint : x^154680 < 2^3264000*y^123240)
    (low : y^4 ≤ 2^7*x^5) (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) :
    K^7 ≤ 2^106*L^3 ∧ L^3 ≤ 2^8*K^7 ∧ (L < 2^414 ∨ L^7 ≤ 2^11*K^16) := by
  have py := hx.trans lt
  have less : K < x+i := by
    apply Nat.lt_of_mul_lt_mul_left (a:=y+i)
    rw [←sk,pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have high : 2^47 ≤ y := by omega
  have big : 2048 ≤ x := by omega
  obtain ⟨k₁,k₂⟩ := shifted big lt hi (by decide) sk
  obtain ⟨l₁,l₂⟩ := shifted big lt hj (by decide) cl
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^9*y^7)
    calc
      _ = (y*K)^7*(x^3)^3 := by ring
      _ ≤ 2*((x^2)^7*(y*L)^3) := combine 7 3 (by decide) k₁ l₂
      _ = (2*x^9*y^3*L^3)*x^5 := by ring
      _ ≤ (2*x^9*y^3*L^3)*(2^105*y^4) := Nat.mul_le_mul_left _ (ratio high joint)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^14*y^3)
    calc
      _ = (x^2)^7*(y*L)^3 := by ring
      _ ≤ 2*((y*K)^7*(x^3)^3) := combine 7 3 (by decide) k₂ l₁
      _ = (2*x^9*y^3*K^7)*y^4 := by ring
      _ ≤ (2*x^9*y^3*K^7)*(2^7*x^5) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  · rcases split with small|tall
    · left
      have h : y^1 ≤ 2^250*x^0 := by simpa using small.le
      have t : x^154680*1^25500 < 2^3264000*y^123240 := by simpa using joint
      have cap : y*L ≤ (2*x)^3 :=
        (Nat.mul_le_mul_right _ (by omega : y ≤ y+j)).trans
          (cl.symm.trans_le (Nat.pow_le_pow_left (by omega) _))
      have res := Tight.sieve (c:=51560) (H:=414) (m:=0) hx py (by decide) t cap h
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simpa only [pow_zero,mul_one] using res
    right
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^32*y^7)
    calc
      _ = (x^2)^16*(y*L)^7 := by ring
      _ ≤ 2*((y*K)^16*(x^3)^7) := combine 16 7 (by decide) k₂ l₁
      _ = (2*x^21*y^7*K^16)*y^9 := by ring
      _ ≤ (2*x^21*y^7*K^16)*(2^10*x^11) := Nat.mul_le_mul_left _ tall
      _ = _ := by ring

#print axioms window
#print axioms sizes
end ErdosWoods.Three.Benelux.Search43
