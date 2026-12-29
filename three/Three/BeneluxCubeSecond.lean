import Three.BeneluxCubeSpacing

/-!
# A cubic Thue equation with consecutive or distance-two coefficients

Starting at n = 4, the separation inequality forces b² to exceed
4 H(n) (4B)^n for every n. No upper bound on either cube root is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three.Benelux.Cube

private theorem step_two {n : ℕ} (hn : 24≤n) : height (n+2) = height n * 27 := by
  rw [height_tail (by omega),height_tail hn,show n+2+(n+2)/2=n+n/2+3 by omega,pow_add]
  rfl

private theorem numerical (n : ℕ) (hn : 4≤n) :
    64*(height n)^2*height (n+1)*4008^(n+1) ≤ (1000^n)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<26
    · have small : ∀ m : Fin 26, 4≤m.val →
          64*(height m)^2*height (m.val+1)*4008^(m.val+1) ≤ (1000^m.val)^2 := by
        decide +kernel
      exact small ⟨n,h⟩ hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2≤n)
    have prev := ih k (by omega) (by omega)
    have growth : 27^3 * 4008^2 ≤ (1000^2)^2 := by decide
    rw [step_two (by omega),show k+2+1=k+1+2 by omega,
      step_two (by omega),pow_add 4008,pow_add 1000]
    convert Nat.mul_le_mul prev growth using 1 <;> ring

private theorem comparison {A B : ℕ} (large : 1000 ≤ A) (gap : B≤A+2)
    (n : ℕ) (hn : 4≤n) :
    64*(height n)^2*height (n+1)*(4*B)^(n+1) ≤ (A^n)^2 := by
  let T := 64*(height n)^2*height (n+1)
  have ab : 4*B*1000 ≤ 4008*A := by omega
  have ex (m : ℕ) : m^(n+1)*m^(n-1)=(m^n)^2 := by
    rw [←pow_add,←pow_mul,show n+1+(n-1)=n*2 by omega]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < ((1000:ℕ)^n)^2)
  calc
    T*(4*B)^(n+1)*(1000^n)^2 = T*((4*B*1000)^(n+1)*1000^(n-1)) := by
      rw [←ex 1000,mul_pow (4*B) 1000];ring
    _ ≤ T*((4008*A)^(n+1)*A^(n-1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left ab _) (Nat.pow_le_pow_left large _))
    _ = T*4008^(n+1)*(A^n)^2 := by rw [←ex A,mul_pow 4008];ring
    _ ≤ (A^n)^2*(1000^n)^2 := by
      rw [mul_comm ((A^n)^2)]
      exact Nat.mul_le_mul_right _ (numerical n hn)

private theorem grow {A B b : ℕ} (large : 1000 ≤ A) (gap : B≤A+2)
    (start : A^3 < 4*b) (n : ℕ) (hn : 4≤n)
    (approx : ∀ k : ℕ, 4≤k →
      A^k*b^2 ≤ 2*height k*b^3 + 2*height k*(4*B)^k*A^k) :
    4*height n*(4*B)^n < b^2 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have cap : 4*B ≤ 5*A := by omega
    have eq : 64*height 4*(4*B)^4 ≤ A^6 := by
      calc
        _ ≤ 64*height 4*(5*A)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 4)
        _ = (64*height 4*5^4)*A^4 := by ring
        _ ≤ (1000:ℕ)^2*A^4 := Nat.mul_le_mul_right _ (by decide +kernel)
        _ ≤ A^2*A^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large 2)
        _ = A^6 := by ring
    linarith only [Nat.pow_lt_pow_left start (by decide : 2 ≠ 0),eq]
  | succ n hn ih =>
    have low : A^n < 4*height n*b := by
      by_contra! le
      have bad := Nat.mul_lt_mul_of_pos_right ih (by positivity : 0 < A^n)
      linarith only [bad,approx n hn,Nat.mul_le_mul_right (b^2) le]
    have e := (comparison large gap n hn).trans_lt (Nat.pow_lt_pow_left low (by decide : 2≠0))
    apply Nat.lt_of_mul_lt_mul_left (a:=16*(height n)^2)
    linarith only [e]

/-- Two distinct cubes cannot arise as quotients of a matched pair
at distance one or two beyond the absolute starting threshold. -/
theorem no_pair {A B a b : ℕ} (large : 1000 ≤ A) (lt : A<B) (gap : B≤A+2)
    (bp : 1<b) (ba : b≤a) (eq : A*a^3+B=B*b^3+A) : False := by
  have base := second_spacing (by omega) lt gap bp eq
  have ub := grow large gap base (2*b) (by omega)
    (fun _ hn => separation_sharp (by omega) lt gap (by omega) ba eq (by omega))
  have h : b < 2^b := Nat.lt_two_pow_self
  have c := Nat.pow_le_pow_left (show 2 ≤ 4*B by omega) (2*b)
  rw [mul_comm 2 b,pow_mul] at c
  rw [mul_comm 2 b] at ub
  have := Nat.pow_lt_pow_left h (by decide : 2≠0)
  have d : 1 ≤ 4*height (b*2) := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have z := Nat.mul_le_mul_right ((4*B)^(b*2)) d
  omega

#print axioms no_pair
end ErdosWoods.Three.Benelux.Cube
