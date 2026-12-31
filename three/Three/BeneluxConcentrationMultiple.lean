import Three.BeneluxConcentrationNear

/-!
# Separation from multiples of the neutral prime

For a close approximation bX ≈ ar the error in the equation for the
squares must pay either r² or V, according to the order of divisibility.
These alternatives charge the two coefficients separately. In particular
the denominator b need not multiply the full multiplier cost s.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Concentration

variable {s V X a b d r M p j k e q : ℕ}

private theorem square_errors (low : 2<s) (bp : 0<b) (dp : 0<d)
    (x : 5*d≤X) (y : 5*b≤X) :
    5*(s*d^2+b^2*(s-2)) < 2*s*(b*X*d) := by
  have t : 5*d ≤ b*X := x.trans (Nat.le_mul_of_pos_left _ bp)
  have u : 5*b ≤ X*d := y.trans (Nat.le_mul_of_pos_right _ dp)
  have f := Nat.mul_le_mul_left (s*d) t
  have g := Nat.mul_le_mul_left (s*b) u
  have h := Nat.mul_lt_mul_of_pos_left (show s-2<s by omega) (Nat.pow_pos bp : 0<b^2)
  linarith only [f,g,h]

private theorem comparable_cost (low : 2<s) (gap : 2*V+(s-2)=s*X^2)
    (bp : 0<b) (dp : 0<d) (dist : d=Nat.dist (b*X) (a*r))
    (x : 5*d≤X) (y : 5*b≤X) (dv : M∣V) (dr : M∣r^2) :
    5*M < 12*s*(b*X*d) := by
  have err := square_errors low bp dp x y
  have dv' := dvd_mul_of_dvd_right dv (2*b^2)
  have dr' : M∣s*(a*r)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dr _) _
  have eq : 2*b^2*V+b^2*(s-2)=s*(b*X)^2 := by
    linarith only [congrArg (fun t => b^2*t) gap]
  have sp : 0<s*(b*X*d) := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos bp (by omega)) dp)
  rcases le_total (b*X) (a*r) with l|l
  · have val : a*r=b*X+d := by rw [Nat.dist_eq_sub_of_le l] at dist; omega
    have id : s*(a*r)^2=2*b^2*V+(2*s*(b*X*d)+(s*d^2+b^2*(s-2))) := by
      rw [val];linarith only [eq]
    rw [id] at dr'
    have dv := (Nat.dvd_add_iff_right dv').mpr dr'
    have ub := Nat.le_of_dvd (show 0<2*s*(b*X*d)+(s*d^2+b^2*(s-2)) by
      linarith only [sp,Nat.zero_le (s*d^2+b^2*(s-2))]) dv
    linarith only [ub,err]
  have val : b*X=a*r+d := by rw [Nat.dist_comm,Nat.dist_eq_sub_of_le l] at dist; omega
  have dif : (b*X)^2+d^2=(a*r)^2+2*(b*X*d) := by rw [val];ring
  have id : 2*b^2*V+(s*d^2+b^2*(s-2))=s*(a*r)^2+2*s*(b*X*d) := by
    linarith only [eq,congrArg (fun t => s*t) dif]
  have lt : s*(a*r)^2<2*b^2*V := by linarith only [err,id,sp]
  have ub := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv' dr')
  have sub := Nat.sub_add_cancel lt.le
  linarith only [ub,sub,id,sp,Nat.zero_le (s*d^2+b^2*(s-2))]

/-- A small distance forces either the numerator cost or the denominator
cost to be large. -/
theorem comparable_alternative (low : 2<s) (gap : 2*V+(s-2)=s*X^2)
    (ap : 0<a) (bp : 0<b) (cmp : r^2∣V ∨ V∣r^2) (ne : b*X≠a*r) :
    X < 4*s*a^2*Nat.dist (b*X) (a*r) ∨ X < 5*b*Nat.dist (b*X) (a*r) := by
  by_contra! small
  let d := Nat.dist (b*X) (a*r)
  have dp : 0<d := Nat.dist_pos_of_ne ne
  have x : 5*d≤X := (Nat.mul_le_mul_right _ (show 5≤4*s*a^2 from
    le_trans (show 5≤4*s by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos ap)))).trans small.1
  have y : 5*b≤X := (Nat.le_mul_of_pos_right _ dp).trans small.2
  have u (M : ℕ) := comparable_cost (M:=M) low gap bp dp rfl x y
  rcases cmp with c|c
  · have cost := u _ c (dvd_refl _)
    have h : (b*X)^2 ≤ (a*r)^2+2*(b*X*d) := by
      rcases le_total (b*X) (a*r) with l|l
      · exact (Nat.pow_le_pow_left l _).trans (Nat.le_add_right _ _)
      have val : b*X=a*r+d := by unfold d;rw [Nat.dist_comm,Nat.dist_eq_sub_of_le l];omega
      rw [val];nlinarith only [Nat.zero_le (d^2)]
    have room : (12*s*a^2+10)*d≤5*(b*X) := by
      have z : 2≤s*a^2 := low.le.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos ap))
      have t : 4*s*a^2*d ≤ b*X := small.1.trans (Nat.le_mul_of_pos_left _ bp)
      have v : 12*s*a^2+10≤5*(4*s*a^2) := by linarith only [z]
      linarith only [Nat.mul_le_mul_right d v,t]
    linarith only [Nat.mul_lt_mul_of_pos_left cost (Nat.pow_pos ap : 0<a^2),h,
      Nat.mul_le_mul_right (b*X) room]
  have cost := u _ (dvd_refl _) c
  have sc : 25*V<12*s*X^2 := by
    have t : 5*b*d≤X := small.2
    linarith only [cost,Nat.mul_le_mul_left (s*X) t]
  have xx : 25 ≤ X^2 := (Nat.pow_le_pow_left (show 5≤X by omega) 2)
  linarith only [sc,gap,Nat.mul_le_mul_left s xx,show s-2≤s by omega]

theorem prime_cofactor_alternative (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (ap : 0<a) (bp : 0<b) (aq : a<q) (k : ℕ) :
    q < 4*s*a^2*Nat.dist (b*q) (a*p^k) ∨ q < 5*b*Nat.dist (b*q) (a*p^k) := by
  have ne : b*X≠a*p^(e+k) := by
    intro bad
    have d : q∣a*p^(e+k) := by
      rw [←bad,center]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases hq.dvd_mul.mp d with u|u
    · exact aq.not_ge (Nat.le_of_dvd ap u)
    exact pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow u)).symm
  have cmp : (p^(e+k))^2∣p^j ∨ p^j∣(p^(e+k))^2 := by
    rw [←pow_mul]
    exact (le_total _ _).imp (Nat.pow_dvd_pow _) (Nat.pow_dvd_pow _)
  have h := comparable_alternative low gap ap bp cmp ne
  rw [center,pow_add,mul_left_comm b,mul_left_comm a,Nat.dist_mul_left,
    mul_left_comm (4*s*a^2),mul_left_comm (5*b)] at h
  exact h.imp Nat.lt_of_mul_lt_mul_left Nat.lt_of_mul_lt_mul_left

/-- No power of p can come within d of a nonzero multiple of q in the
indicated range. In particular the right-hand cost is linear in d. -/
theorem multiple_far (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    (center : X=p^e*q) (low : 2<s) (gap : 2*p^j+(s-2)=s*X^2)
    (bp : 0<b) (near : Nat.dist (b*q) (p^k) ≤ d) (small : 4*s*d≤q) :
    q^2 < 5*d*(p^k+d) := by
  have c := prime_cofactor_alternative hp hq pq center low gap
    (show 0<1 by decide) bp hq.one_lt k
  rw [one_pow,mul_one,one_mul] at c
  have z : q < 5*b*d := by
    rcases c with g|g
    · exact (g.not_ge ((Nat.mul_le_mul_left _ near).trans small)).elim
    exact g.trans_le (Nat.mul_le_mul_left _ near)
  have u : b*q ≤ p^k+d := by unfold Nat.dist at near; omega
  calc
    q^2 < 5*b*d*q := by rw [pow_two];exact Nat.mul_lt_mul_of_pos_right z hq.pos
    _ = 5*d*(b*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ u

#print axioms prime_cofactor_alternative
#print axioms multiple_far
end ErdosWoods.Three.Benelux.Concentration
