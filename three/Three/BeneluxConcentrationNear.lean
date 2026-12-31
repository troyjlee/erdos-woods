import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A gap around every multiple of a power of the center base

If V is a power of p then V and (p^k)² are comparable by divisibility.
Their smaller member divides the difference between 2b²V and s(a p^k)².
When a p^k lies close to bX, the center equation makes this difference
both nonzero and too small. This uses the square of the approximating
power even when the signed error is only known modulo the first power.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Concentration

variable {s V X a b d r M p j k e q : ℕ}

private theorem error_terms (ap : 0<a) (bp : 0<b) (dp : 0<d)
    (small : (2*s+2)*a^2*b*d≤X) :
    s*d^2+b^2*(s-2)<b*X*d := by
  have h : (2*s+2)*b*d ≤ X := by
    have := Nat.le_mul_of_pos_right (2*s+2) (Nat.pow_pos ap : 0<a^2)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)).trans small
  have t : 2*s*d<X := by
    have l := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right (2*s+2) bp)
    nlinarith only [l,h,dp]
  have u : 2*s*b<X := by
    have l := Nat.le_mul_of_pos_right ((2*s+2)*b) dp
    nlinarith only [l,h,bp]
  have one : 2*s*d^2<b*X*d := by
    rw [show 2*s*d^2=2*s*d*d by ring]
    exact Nat.mul_lt_mul_of_pos_right (t.trans_le (Nat.le_mul_of_pos_left X bp)) dp
  have two : 2*b^2*(s-2)<b*X*d := by
    calc
      _ ≤ 2*b^2*s := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = b*(2*s*b) := by ring
      _ < b*X := Nat.mul_lt_mul_of_pos_left u bp
      _ ≤ _ := Nat.le_mul_of_pos_right _ dp
  linarith only [one,two]

/-- A rational approximation to X by a multiple of r, where r² and V
are comparable by divisibility. -/
theorem comparable_gap (xp : 1<X) (low : 2<s) (gap : 2*V+(s-2)=s*X^2)
    (ap : 0<a) (bp : 0<b) (cmp : r^2∣V ∨ V∣r^2) (ne : b*X≠a*r) :
    X < (2*s+2)*a^2*b*Nat.dist (b*X) (a*r) := by
  by_contra! small
  let d := Nat.dist (b*X) (a*r)
  have dp : 0<d := Nat.dist_pos_of_ne ne
  have err := error_terms ap bp dp small
  have ex : 0<b*X*d := Nat.mul_pos (Nat.mul_pos bp (by omega)) dp
  have A : 1≤a^2 := Nat.pow_pos ap
  have xx : X^2 ≤ V := by
    have z := Nat.mul_le_mul_right (s-2) (show 1≤X^2 from Nat.pow_pos (by omega))
    nlinarith only [z,gap,show s-2+2=s by omega,congrArg (fun z => z*X^2) (show s-2+2=s by omega)]
  obtain ⟨M,dv,dr,m⟩ : ∃ M : ℕ, M∣V ∧ M∣r^2 ∧ (M=V ∨ M=r^2) := by
    rcases cmp with c|c
    · exact ⟨_,c,dvd_refl _,.inr rfl⟩
    exact ⟨_,dvd_refl _,c,.inl rfl⟩
  have dv' := dvd_mul_of_dvd_right dv (2*b^2)
  have dr' : M∣s*(a*r)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dr _) _
  have eq : 2*b^2*V+b^2*(s-2)=s*(b*X)^2 := by
    linarith only [congrArg (fun t => b^2*t) gap]
  have bound : (2*s+2)*a^2*(b*X*d) ≤ X^2 := by
    linarith only [Nat.mul_le_mul_right X small]
  rcases lt_or_gt_of_ne ne with lt|lt
  · have val : a*r=b*X+d := by
      unfold d;rw [Nat.dist_eq_sub_of_le lt.le];omega
    have id : s*(a*r)^2=2*b^2*V+(2*s*(b*X*d)+(s*d^2+b^2*(s-2))) := by
      rw [val];linarith only [eq]
    rw [id] at dr'
    have div := (Nat.dvd_add_iff_right dv').mpr dr'
    have ub := Nat.le_of_dvd (show 0<2*s*(b*X*d)+(s*d^2+b^2*(s-2)) by
      have := Nat.mul_pos (show 0<2*s by omega) ex;omega) div
    have lb : X^2 ≤ a^2*M := by
      rcases m with rfl|rfl
      · exact xx.trans (Nat.le_mul_of_pos_left _ A)
      rw [←mul_pow]
      exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ bp).trans lt.le) _
    have h : M < (2*s+2)*(b*X*d) := by linarith only [ub,err,ex]
    linarith only [Nat.mul_lt_mul_of_pos_left h A,lb,bound]
  have val : b*X=a*r+d := by
    unfold d;rw [Nat.dist_comm,Nat.dist_eq_sub_of_le lt.le];omega
  have dif : (b*X)^2+d^2=(a*r)^2+2*(b*X*d) := by rw [val];ring
  have id : 2*b^2*V+(s*d^2+b^2*(s-2))=s*(a*r)^2+2*s*(b*X*d) := by
    linarith only [eq,congrArg (fun t => s*t) dif]
  have lt' : s*(a*r)^2<2*b^2*V := by
    have z := Nat.le_mul_of_pos_left (b*X*d) (show 0<2*s by omega)
    omega
  have ub := Nat.le_of_dvd (Nat.sub_pos_of_lt lt') (Nat.dvd_sub dv' dr')
  have nz := Nat.mul_pos (show 0<s by omega) (Nat.pow_pos dp : 0<d^2)
  have h : M < 2*s*(b*X*d) := by omega
  have lb : X^2 ≤ a^2*M+2*(b*X*d) := by
    rcases m with rfl|rfl
    · exact (xx.trans (Nat.le_mul_of_pos_left _ A)).trans (Nat.le_add_right _ _)
    have l := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left X bp) 2
    rw [←mul_pow]
    omega
  linarith only [Nat.mul_lt_mul_of_pos_left h A,lb,bound,Nat.mul_le_mul_right (b*X*d) A]

/-- A uniform bound for approximations of X by rational multiples of
any power of p. No primality is needed for this statement. -/
theorem power_gap (xp : 1<X) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (ap : 0<a) (bp : 0<b) (ne : b*X≠a*p^k) :
    X < (2*s+2)*a^2*b*Nat.dist (b*X) (a*p^k) := by
  apply comparable_gap xp low gap ap bp _ ne
  rw [←pow_mul]
  exact (le_total (k*2) j).imp (Nat.pow_dvd_pow _) (Nat.pow_dvd_pow _)

/-- Transfer to the neutral prime, with exact equality excluded by
primality. The bound is simultaneous in k, a and b. -/
theorem prime_cofactor_gap (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (ap : 0<a) (bp : 0<b) (aq : a<q) (k : ℕ) :
    q < (2*s+2)*a^2*b*Nat.dist (b*q) (a*p^k) := by
  have pp : 0<p^e := Nat.pow_pos hp.pos
  have xp : 1<X := by rw [center];exact hq.one_lt.trans_le (Nat.le_mul_of_pos_left _ pp)
  have ne : b*X≠a*p^(e+k) := by
    intro bad
    have d : q∣a*p^(e+k) := by
      rw [←bad,center]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases hq.dvd_mul.mp d with u|u
    · exact aq.not_ge (Nat.le_of_dvd ap u)
    exact pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow u)).symm
  have h := power_gap xp low gap ap bp ne
  rw [center,pow_add,mul_left_comm b,mul_left_comm a,Nat.dist_mul_left,
    mul_left_comm ((2*s+2)*a^2*b)] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- In the separated range, even multiplying by small coefficients on
either side cannot bring q close to a power of p. -/
theorem prime_cofactor_clearance (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (far : 2^22*s<q) (ap : 0<a) (bp : 0<b) (aq : a<q) (k : ℕ) :
    2^20 < a^2*b*Nat.dist (b*q) (a*p^k) := by
  have g := far.trans (prime_cofactor_gap hp hq pq center low gap ap bp aq k)
  apply Nat.lt_of_mul_lt_mul_left (a:=4*s)
  calc
    _ = 2^22*s := by ring
    _ < _ := g
    _ = (2*s+2)*(a^2*b*Nat.dist (b*q) (a*p^k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

#print axioms power_gap
#print axioms prime_cofactor_gap
#print axioms prime_cofactor_clearance

end ErdosWoods.Three.Benelux.Concentration
