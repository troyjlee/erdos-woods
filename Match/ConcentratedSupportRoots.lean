import Match.ConcentratedSupportBudget

/-!
# A root modulo a large centre divisor

Suppose T is an endpoint quotient, T=zⁿ, n≥2. If A divides
the smaller centre X and z−1, write X=A b and z=1+A c.
Reducing the gap equation modulo A² shows A divides one of
s b ± 2 n c. The quadratic term of the binomial expansion ensures
2 n c < s b, so A < 2 s b. The negative root for n=2 is similar.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ErdosWoods.Three.ConcentratedSupport

private theorem lower_binomial (n t : ℕ) :
    2+2*n*t+n*(n-1)*t^2 ≤ 2*(t+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (t+1)]
    have h := Nat.mul_le_mul_right (t+1) ih
    cases n with
    | zero => norm_num; linarith
    | succ n =>
      simp only [Nat.succ_sub_one] at *
      linarith only [h,Nat.zero_le ((n+1)*n*t^3)]

private theorem expansion (A c n : ℕ) :
    ∃ g : ℕ, (A*c+1)^n=1+n*(A*c)+g*A^2 := by
  induction n with
  | zero => exact ⟨0,by ring⟩
  | succ n ih =>
    obtain ⟨g,h⟩ := ih
    exact ⟨g*(A*c+1)+n*c^2,by rw [pow_succ,h];ring⟩

variable {x y s z n A b P Q : ℕ}

theorem root_factor (lt : x<y) (hx : 1000≤x) (lo : 1155≤s)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (hn : 2≤n)
    (form : y=x*z^n ∨ y+2=(x+2)*z^n)
    (split : x+1=A*b) (root : A∣z-1 ∨ (n=2 ∧ A∣z+1)) :
    A<2*s*b := by
  have ap := Nat.pos_of_mul_pos_right (by omega : 0<A*b)
  have bp := Nat.pos_of_mul_pos_left (by omega : 0<A*b)
  have zp : 1≤z := by
    by_contra! bad
    rw [show z=0 by omega,zero_pow (by omega : n≠0),mul_zero,mul_zero] at form
    omega
  have eq : (2*z^n=2+s*(A*b)^2+s*(A*b)) ∨ (2*z^n+s*(A*b)=2+s*(A*b)^2) := by
    rw [←split]
    rcases form with e|e
    · left
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
      linarith only [e,gap,Nat.sub_add_cancel lt.le]
    right
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [e,gap,Nat.sub_add_cancel lt.le]
  have small : z^n≤s*(A*b)^2 := by
    have m : 1≤s*(A*b) := by rw [←split]; exact Nat.mul_pos (by omega) (by omega)
    have t := Nat.mul_le_mul_left (s*(A*b)) (show 4≤A*b by omega)
    rcases eq with e|e <;> linarith only [e,m,t]
  have sep : 64*(s*(A*b)^2)<(s*(A*b))^2 := by
    have h := Nat.mul_lt_mul_of_pos_right (show 64<s by omega)
      (by positivity : 0<s*(A*b)^2)
    linarith only [h]
  have step {i j : ℕ} (le : A*i<A*j) : A*i+A≤A*j := by
    have g := Nat.lt_of_mul_lt_mul_left le
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left A (show i+1≤j from g)
  rcases root with root|⟨rfl,root⟩
  · obtain ⟨c,hc⟩ := root
    have zf : z=A*c+1 := by omega
    have low : 2*n*c<s*b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=A)
      have d := lower_binomial n (A*c)
      rw [←zf] at d
      have h := Nat.mul_le_mul_right (n*(A*c)^2) (show n≤2*(n-1) by omega)
      by_contra! bad
      linarith only [Nat.pow_le_pow_left bad 2,d,h,sep,small,Nat.zero_le (n*(A*c)),
        Nat.zero_le (z^n)]
    obtain ⟨g,eg⟩ := expansion A c n
    rw [←zf] at eg
    rcases eq with e|e
    · have t : A*(2*g)+2*n*c=A*(s*b^2)+s*b := by
        apply Nat.eq_of_mul_eq_mul_left ap
        linarith only [e,eg]
      have h := step (show A*(s*b^2)<A*(2*g) by omega)
      linarith only [t,h,Nat.zero_le (n*c),Nat.mul_pos (by omega : 0<s) bp]
    have t : A*(2*g)+2*n*c+s*b=A*(s*b^2) := by
      apply Nat.eq_of_mul_eq_mul_left ap
      linarith only [e,eg]
    have h := step (show A*(2*g)<A*(s*b^2) by omega)
    linarith only [t,h,low]
  obtain ⟨c,hc⟩ := root
  have low : 4*c<s*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    by_contra! bad
    have h : s*(A*b)≤8*z := by linarith only [bad,hc,zp]
    linarith only [Nat.pow_le_pow_left h 2,small,sep]
  have eg : z^2+2*(A*c)=1+(A*c)^2 := by rw [←hc];ring
  rcases eq with e|e
  · have t : A*(2*c^2)=A*(s*b^2)+s*b+4*c := by
      apply Nat.eq_of_mul_eq_mul_left ap
      linarith only [e,eg]
    have h := step (show A*(s*b^2)<A*(2*c^2) by omega)
    linarith only [t,h,low]
  have t : A*(2*c^2)+s*b=A*(s*b^2)+4*c := by
    apply Nat.eq_of_mul_eq_mul_left ap
    linarith only [e,eg]
  have h := step (show A*(2*c^2)<A*(s*b^2) by omega)
  linarith only [t,h,low,Nat.zero_le c]

/-- Each divisor of the remaining centre supported on a root ≡ 1
has a complementary factor of substantial size. -/
theorem root_complement {d : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (split : x+1=P*(A*d)) (paid : (x+1)*P^9∣y+1)
    (hn : 2≤n) (form : y=x*z^n ∨ y+2=(x+2)*z^n)
    (root : A∣z-1 ∨ (n=2 ∧ A∣z+1)) :
    x+1<2^229*d^10 := by
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    have l : x∣y := div 0 (by decide)
    rw [e,zero_dvd_iff] at l
    omega)
  have st := Benelux.Shared.dividing_start hx lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := Benelux.Shared.dividing_gap_1155 (by omega) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  have e : x+1=A*(P*d) := by rw [split];ring
  have budget := root_factor lt st lo gap hn form e root
  apply paid_lower lt same div gap ⟨A*d,split⟩ paid
  calc
    _ = A*(P*d) := e
    _ < 2*s*(P*d)*(P*d) := Nat.mul_lt_mul_of_pos_right budget
      (Nat.pos_of_mul_pos_left (by omega : 0<A*(P*d)))
    _ = _ := by ring

#print axioms root_complement
end ErdosWoods.Three.ConcentratedSupport
