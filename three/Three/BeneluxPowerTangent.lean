import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.Parity

/-!
# A spacing bound uniform in the common odd exponent

Suppose A aⁿ + h = (A+h)bⁿ and write d=a−b. For odd n at least
three the integer K = (2A+h)nd − h(a+b) is positive and even.
The first two Taylor terms then show that A² < 2b.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ErdosWoods.Three.Benelux.Powers

private def F (b d : ℤ) (n : ℕ) : ℤ :=
  (n*d+2*b+d)*b^n + (n*d-2*b-d)*(b+d)^n

private def G (b d : ℤ) (n : ℕ) : ℤ :=
  b^(n+1)+(n*d-b)*(b+d)^n

private theorem lower {b d : ℤ} (hb : 2≤b) (hd : 1≤d) :
    ∀ n : ℕ, 3≤n → 2*(n:ℤ)*d < F b d n := by
  have g : ∀ n : ℕ, 0 ≤ G b d n := by
    intro n
    induction n with
    | zero => simp [G]
    | succ n ih =>
      rw [show G b d (n+1)=b*G b d n+(n+1:ℤ)*d^2*(b+d)^n by
        unfold G;push_cast;rw [pow_succ b (n+1),pow_succ (b+d)];ring]
      positivity
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    have p : 6 < 4*b+2*d := by omega
    have f : d ≤ d^3 := by
      simpa using pow_le_pow_right₀ hd (by decide : 1≤3)
    have t := mul_le_mul_of_nonneg_left f (show 0 ≤ 4*b+2*d by omega)
    unfold F
    push_cast
    linarith only [t,mul_lt_mul_of_pos_right p (show 0<d by omega)]
  | succ n hn ih =>
    rw [show F b d (n+1)=b*F b d n+d*G b d n by
      unfold F G;push_cast;rw [pow_succ,pow_succ];ring,Nat.cast_succ]
    have z : (n:ℤ)+1 ≤ b*n := by nlinarith [show 3≤(n:ℤ) by omega]
    linarith only [mul_lt_mul_of_pos_left ih (show 0<b by omega),
      mul_le_mul_of_nonneg_right z (show 0≤d by omega),
      mul_nonneg (show 0≤d by omega) (g n)]

private theorem taylor {b d : ℤ} (hb : 2≤b) (hd : 1≤d) (n : ℕ) :
    (2*b^2+2*n*d*b+((n:ℤ)^2-n)*d^2)*b^n ≤ 2*b^2*(b+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0≤(n:ℤ)^2-n := by
      rcases n.eq_zero_or_pos with h|h
      · simp [h]
      nlinarith [show 1≤(n:ℤ) by omega]
    rw [pow_succ b n,pow_succ (b+d) n,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0≤b+d by omega),
      mul_nonneg p (by positivity : 0≤d^3*b^n)]


private theorem bound {A h b d : ℤ} {n : ℕ}
    (ha : 4 ≤ A) (hh : 1 ≤ h) (hg : h ≤ 2) (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hn : 3 ≤ n) (odd : Odd n) (eq : A*(b+d)^n + h = (A+h)*b^n) :
    A^2 < 2*b := by
  let L := (b+d)^n-b^n
  have np : 3 ≤ (n:ℤ) := by omega
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have hp : 0 < h := by omega
  have lp : 0 < L := sub_pos.mpr (pow_lt_pow_left₀ (by omega) bp.le (by omega))
  have p : 0 ≤ (n:ℤ)^2-n := by nlinarith
  have q : (2*n*d*b+((n:ℤ)^2-n)*d^2)*b^n ≤ 2*b^2*L := by
    dsimp [L]
    linarith only [taylor hb hd n]
  have lb : n*d*b^n ≤ b*L := by
    apply le_of_mul_le_mul_left _ (show 0<2*b by omega)
    linarith only [q,mul_nonneg p (by positivity : 0 ≤ d^2*b^n)]
  have small : A*n*d < h*b := by
    apply lt_of_mul_lt_mul_right _ (pow_pos bp n).le
    dsimp [L] at lb
    linarith only [mul_le_mul_of_nonneg_left lb (show 0≤A by omega),
      congrArg (fun z : ℤ => z*b) eq, mul_pos hp bp]
  have sm : A*n*d < 2*b :=
    small.trans_le (mul_le_mul_of_nonneg_right hg bp.le)
  have den : 0 ≤ 2*b-((n:ℤ)-1)*d := by
    linarith only [sm,hd,(show 0 ≤ (n:ℤ)*d by positivity),mul_le_mul_of_nonneg_right ha
      (by positivity : 0 ≤ (n:ℤ)*d)]
  let K := (2*A+h)*n*d - h*(2*b+d)
  have kl : K*L=h*(F b d n-2*n*d) := by
    dsimp [K,L,F]
    linarith only [congrArg (fun z : ℤ => z*(2*n*d)) eq]
  have kp : 2 ≤ K := by
    have pos : 0 < K*L := kl.symm ▸ mul_pos hp (sub_pos.mpr (lower hb hd n hn))
    have kpos : 0 < K := pos_of_mul_pos_left pos lp.le
    obtain ⟨m,hm⟩ := odd
    have e : K=2*(A*n*d+h*((m:ℤ)*d-b)) := by
      dsimp [K]; rw [hm]; push_cast; ring
    omega
  have upper : 2*b^2*F b d n ≤ n*((n:ℤ)-1)^2*d^3*b^n := by
    have z := mul_le_mul_of_nonneg_right q den
    dsimp [L] at z
    unfold F
    linarith only [z]
  have sharp : 2*b < (n:ℤ)^2*d^2 := by
    have loss : h*((n:ℤ)-1)^2 ≤ 2*(n:ℤ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ((n:ℤ)-1)),np]
    apply lt_of_mul_lt_mul_right _ (show 0≤2*(n:ℤ)*d*b^n by positivity)
    linarith only [congrArg (fun z : ℤ => z*(2*b^2)) kl,
      mul_le_mul_of_nonneg_left lb (show 0 ≤ 4*b by omega),
      mul_le_mul_of_nonneg_right kp (by positivity : 0 ≤ 2*b^2*L),
      mul_le_mul_of_nonneg_left upper hp.le,
      mul_le_mul_of_nonneg_right loss (by positivity : 0 ≤ (n:ℤ)*d^3*b^n),
      (by positivity : 0 < h*n*d*b^2)]
  apply lt_of_mul_lt_mul_right _ (show 0≤2*b by omega)
  linarith only [mul_le_mul_of_nonneg_right sharp.le (sq_nonneg A),
    pow_lt_pow_left₀ sm (by positivity) (by decide : 2≠0)]

theorem strict {A B a b n : ℕ} (lt : A < B) (bp : 1 < b) (hn : 0 < n)
    (eq : A*a^n+B=B*b^n+A) : b<a := by
  by_contra! e
  have p : 1 < b^n := Nat.one_lt_pow (by omega) bp
  have f := Nat.mul_le_mul_left A (Nat.pow_le_pow_left e n)
  have g := Nat.mul_lt_mul_of_pos_left lt (show 0 < b^n-1 by omega)
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm _ A,mul_comm _ B] at g
  omega

/-- An elementary spacing estimate uniform over all odd exponents at least three. -/
theorem spacing {A B a b n : ℕ} (ha : 4 ≤ A) (lt : A<B) (gap : B ≤ A+2)
    (bp : 1 < b) (hn : 3 ≤ n) (odd : Odd n) (eq : A*a^n+B=B*b^n+A) :
    A^2 < 2*b := by
  have ba := strict lt bp (by omega : 0<n) eq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ba.le
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have e : A*(b+d)^n + h = (A+h)*b^n := by omega
  have z := bound (A:=(A:ℤ)) (h:=(h:ℤ)) (b:=(b:ℤ)) (d:=(d:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) hn odd (by exact_mod_cast e)
  exact_mod_cast z

#print axioms spacing
end ErdosWoods.Three.Benelux.Powers
