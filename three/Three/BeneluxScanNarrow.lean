import Three.BeneluxScanSizes

/-!
# Using both residuals to narrow the cube-base interval

Raise the two shifted quotient comparisons to powers 215040 and 91800.
After cancelling x and y against the joint height comparison, the powers
of the residuals recover the base identities. Taking a 21760th root
then leaves an inequality with small integer exponents.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3300000
namespace ErdosWoods.Three.Benelux.Search43

private theorem large_comparison {u v w z : ℕ} (a : 63*u ≤ 64*v) (b : 63*w ≤ 64*z) :
    u^215040*w^91800 ≤ 2^21760*(v^215040*z^91800) := by
  have cost : (64:ℕ)^306840 ≤ 2^21760*63^306840 := by
    have h := Nat.pow_le_pow_left (by decide : (64:ℕ)^15 ≤ 2*63^15) 20456
    rw [mul_pow,←pow_mul,←pow_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide)))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (63:ℕ)^306840)
  calc
    _ = (63*u)^215040*(63*w)^91800 := by
      rw [show 306840=215040+91800 by decide,pow_add,mul_pow,mul_pow];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ (64*v)^215040*(64*z)^91800 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)
    _ = 64^306840*(v^215040*z^91800) := by
      rw [show 306840=215040+91800 by decide,pow_add,mul_pow,mul_pow];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ _ := by rw [←mul_assoc (63^_) (2^_),mul_comm (63^_)];exact Nat.mul_le_mul_right _ cost

private theorem scaled {x y K L R S : ℕ} (hx : 0 < x) (hy : 0 < y)
    (joint : x^154680*(R^38400*S^25500) < 2^3264000*y^123240)
    (hk : 63*(y*K) ≤ 64*x^2) (hl : 63*x^3 ≤ 64*(y*L)) :
    K^215040*(R^38400*S^25500) ≤ 2^(151*21760)*L^91800 := by
  have a : K^215040*y^123240 ≤ 2^21760*x^154680*L^91800 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^275400*y^91800)
    calc
      _ = (y*K)^215040*(x^3)^91800 := by
        rw [mul_pow,←pow_mul,show y^215040=y^91800*y^123240 by rw [←pow_add]]
        change _ = _ * x^275400
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ 2^21760*((x^2)^215040*(y*L)^91800) := large_comparison hk hl
      _ = _ := by
        rw [←pow_mul,mul_pow,show x^(2*215040)=x^275400*x^154680 by rw [←pow_add]]
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=123240) hy)
  calc
    _ = K^215040*y^123240*(R^38400*S^25500) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ 2^21760*x^154680*L^91800*(R^38400*S^25500) := Nat.mul_le_mul_right _ a
    _ = 2^21760*L^91800*(x^154680*(R^38400*S^25500)) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ 2^21760*L^91800*(2^3264000*y^123240) := Nat.mul_le_mul_left _ joint.le
    _ = _ := by rw [show 151*21760=21760+3264000 by decide,pow_add];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem pressure {x y i j A C J K L R S : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3)
    (sk : (x+i)^2=(y+i)*K) (cl : (x+j)^3=(y+j)*L) (kl : 2^47 ≤ K)
    (joint : x^154680*(R^38400*S^25500) < 2^3264000*y^123240)
    (idK : A^85 ≤ K*R^2) (idL : (C^2*J)^128 = L^2*S^3) :
    K^9*A^75*C^100*J^50 ≤ 2^151*L^5 := by
  have less : K < x+i := by
    apply Nat.lt_of_mul_lt_mul_left (a:=y+i)
    rw [←sk,pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have big : 2048 ≤ x := by omega
  have bound := scaled hx (hx.trans lt) joint (shifted big lt hi (by decide) sk).1
    (shifted big lt hj (by decide) cl).2
  apply (Nat.pow_le_pow_iff_left (by decide : 21760 ≠ 0)).mp
  calc
    _ = K^195840*(A^85)^19200*((C^2*J)^128)^8500 := by ring
    _ ≤ K^195840*(K*R^2)^19200*(L^2*S^3)^8500 := by
      rw [idL]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left idK _))
    _ = K^215040*(R^38400*S^25500)*L^17000 := by ring
    _ ≤ 2^(151*21760)*L^91800*L^17000 := Nat.mul_le_mul_right _ bound
    _ = (2^151*L^5)^21760 := by rw [mul_pow,←pow_mul,←pow_mul,mul_assoc,←pow_add]

private theorem short_base {C J L S : ℕ} (pj : 0 < J)
    (idL : (C^2*J)^128 = L^2*S^3)
    (ls : L*S^12 < 2^1603 ∨ (L < 2^414 ∧ S < 2^137))
    (small : L < 2^414) : C ≤ 28 := by
  have id : C^256 ≤ L^2*S^3 := by
    rw [←idL,show 256=2*128 by decide,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ pj) _
  by_contra! bad
  rcases ls with high|⟨_,cheap⟩
  · have e : 29^1024 ≤ 2^1603*(2^414)^7 := by
      calc
        _ ≤ C^1024 := Nat.pow_le_pow_left (by omega) _
        _ = (C^256)^4 := by rw [←pow_mul]
        _ ≤ (L^2*S^3)^4 := Nat.pow_le_pow_left id _
        _ = (L*S^12)*L^7 := by ring
        _ ≤ _ := Nat.mul_le_mul high.le (Nat.pow_le_pow_left small.le _)
    exact (by decide : ¬ (29:ℕ)^1024 ≤ 2^1603*(2^414)^7) e
  · have e := ((Nat.pow_le_pow_left (by omega : 29 ≤ C) 256).trans id).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left small.le _) (Nat.pow_le_pow_left cheap.le _))
    exact (by decide : ¬ (29:ℕ)^256 ≤ (2^414)^2*(2^137)^3) e

/-- Both endpoint tests use only A, C and the square quotient K. -/
theorem narrow {A C J K L S : ℕ} (hc : 2 ≤ C) (pj : 0 < J) (kl : 2^47 ≤ K)
    (zu : L ≤ C^128*J) (idL : (C^2*J)^128 = L^2*S^3)
    (ls : L*S^12 < 2^1603 ∨ (L < 2^414 ∧ S < 2^137))
    (split : L < 2^414 ∨ L^7 ≤ 2^11*K^16)
    (pay : K^9*A^75*C^100*J^50 ≤ 2^151*L^5) :
    (C ≤ 28 ∨ A^525*C^700 ≤ 2^1112*K^17) ∧ K^9*A^75 ≤ 2^151*C^540 := by
  constructor
  · rcases split with small|tall
    · exact .inl (short_base pj idL ls small)
    right
    have pk : 0 < K := by omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=63) pk)
    calc
      _ = (K^9*A^75*C^100)^7 := by ring
      _ ≤ (K^9*A^75*C^100*J^50)^7 :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos pj)) _
      _ ≤ (2^151*L^5)^7 := Nat.pow_le_pow_left pay _
      _ = (2^151)^7*(L^7)^5 := by rw [mul_pow,Nat.pow_right_comm L]
      _ ≤ (2^151)^7*(2^11*K^16)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tall _)
      _ = _ := by ring
  · have pc : 0 < C := by omega
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < C^100*J^50)
    calc
      _ = K^9*A^75*C^100*J^50 := by ring
      _ ≤ _ := pay
      _ ≤ 2^151*(C^128*J)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zu _)
      _ = 2^151*C^640*J^5 := by ring
      _ ≤ 2^151*C^640*J^50 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pj (by decide))
      _ = _ := by ring

#print axioms pressure
#print axioms narrow
end ErdosWoods.Three.Benelux.Search43
