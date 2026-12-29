import Three.BeneluxRankJump

/-!
# A cubic obstruction at the endpoint quotients

Write X = x + 1 and H = N + 1. If the endpoint quotients were cubes
u³ and w³ with u = w + d, the factor C = u² + uw + w² of their
difference would divide HX, since d is even. In particular both
cubes would be 1 modulo C. Cubing d² ≡ −3uw then gives C ∣ d⁶ + 27,
which is impossible for H ≤ 2X².
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem cube_divisor {u w d C : ℕ}
    (h : C=d^2+3*u*w) (a : u^3 ≡ 1 [MOD C]) (b : w^3 ≡ 1 [MOD C]) :
    C ∣ d^6+27 := by
  have e : C ∣ d^6+27*(u^3*w^3) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right C (3*d^2*u*w))).mpr
    refine ⟨d^4 + 9*u^2*w^2, ?_⟩
    rw [h]
    ring
  have t := ((a.mul b).mul_left 27).add_left (d^6)
  rw [one_mul,mul_one] at t
  exact (Nat.dvd_iff_mod_eq_zero.mpr
    (Eq.trans t.symm (Nat.dvd_iff_mod_eq_zero.mp e)))

/-- This obstruction needs no support or divisibility hypothesis. -/
theorem no_cubes {X H u w : ℕ} (large : 3 ≤ X) (hp : 0<H) (size : H≤2*X^2)
    (a : u^3=(H*X)*(X+1)+1) (b : w^3=(H*X)*(X-1)+1) : False := by
  have xp : 0<X := by omega
  have wp : 0<w := by
    by_contra! low
    rw [show w=0 by omega] at b
    simp at b
  have wa : w^3+2*(H*X)=u^3 := by
    have f := congrArg (H*X*·) (Nat.sub_add_cancel (by omega : 1≤X))
    linarith only [a,b,f]
  have wu : w < u := by
    by_contra! bad
    exact (show w^3<u^3 by rw [←wa]; exact Nat.lt_add_of_pos_right (by positivity)).not_ge
      (Nat.pow_le_pow_left bad _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le wu.le
  have ed : 2 ∣ d := by
    have g := congrArg (·%2) wa
    rw [Nat.add_mod (w^3),Nat.mul_mod 2, Nat.pow_mod, Nat.pow_mod (w+d), Nat.add_mod w d] at g
    have gen (u v : ℕ) (hu : u<2) (hv : v<2)
        (eq : (u^3%2 + 2 % 2 * v % 2) % 2 = ((u+1)%2)^3%2) : False := by
      interval_cases u <;> simp at eq
    by_contra bad
    have dm : d%2=1 := by omega
    rw [dm] at g
    exact gen _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) g
  have dp : 2 ≤ d := by omega
  let C := d^2+3*(w+d)*w
  have gap : d*C=2*(H*X) := by unfold C; linarith only [wa]
  have dv : C ∣ H*X := by
    obtain ⟨r,hr⟩ := ed
    exact ⟨r,by apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide);rw [hr] at gap;linarith only [gap]⟩
  have rem (z : ℕ) : (H*X)*z+1 ≡ 1 [MOD C] := by
    exact ((Nat.modEq_iff_dvd' (by omega : 1≤H*X*z+1)).mpr
      (by simpa using dvd_mul_of_dvd_left dv z)).symm
  have dc := cube_divisor (show C=d^2+3*(w+d)*w from rfl)
    (by rw [a];exact rem _) (by rw [b];exact rem _)
  have low : 3*w^2 ≤ C := by unfold C; nlinarith [Nat.zero_le (d*w)]
  have wlo : d*X ≤ w := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3*w^2)
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left d low) (le_refl X)
    have g := Nat.mul_le_mul_left (H*X) (show 2*X ≤ 3*(X-1) by omega)
    linarith only [h,g,b,congrArg (· * X) gap]
  have whi : w^3 ≤ 2*X^4 := by
    have t := Nat.mul_le_mul_right (X*X) size
    have f := congrArg (H*X*·) (Nat.sub_add_cancel (by omega : 1≤X))
    linarith only [b,t,f,Nat.mul_pos hp xp]
  have d3 : d^3 ≤ 2*X := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<X^3)
    rw [←mul_pow]
    exact (Nat.pow_le_pow_left wlo 3).trans (by linarith only [whi])
  have d6 : d^6 ≤ 4*X^2 := by
    rw [show 6=3*2 from rfl,pow_mul]
    simpa only [mul_pow,show (2:ℕ)^2=4 from rfl] using Nat.pow_le_pow_left d3 2
  have cmp := Nat.le_of_dvd (by omega) dc
  have square := Nat.pow_le_pow_left ((Nat.mul_le_mul_right X dp).trans wlo) 2
  nlinarith only [low,cmp,d6,square,Nat.pow_le_pow_left large 2]

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem ends : U=(N+1)*(x+1)*(x+1+1)+1 ∧ W=(N+1)*(x+1)*x+1 := by
  have hx := F.hx
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0<x by omega)
    linarith only [F.left,F.gap,Nat.sub_add_cancel F.lt.le]
  apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
  linarith only [F.right,F.gap,Nat.sub_add_cancel F.lt.le]

/-- On the quadratic range, simultaneous power exponents at the two
ends must be coprime. -/
theorem coprime_ends {p q i j : ℕ}
    (small : N+1 ≤ 2*(x+1)^2) (pu : U=p^i) (qw : W=q^j) :
    i.Coprime j := by
  have hx := F.hx
  have sz : 2*(N+1)<8*(x+1)^3 := by
    have t := Nat.pow_le_pow_right (show 0<x+1 by omega) (by decide : 2≤3)
    have z := Nat.pow_pos (show 0<x+1 by omega) (n:=3)
    omega
  have lo := common_power_small F.hx F.lt F.same
    (F.left.trans (congrArg (x*·) pu)) (F.right.trans (congrArg ((x+2)*·) qw)) F.eq sz
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left i j
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right i j
  have u : U=(p^a)^(i.gcd j) := by rw [←pow_mul,mul_comm a,←ha,pu]
  have w : W=(q^b)^(i.gcd j) := by rw [←pow_mul,mul_comm b,←hb,qw]
  have up := F.uvw.1
  rcases (by omega : i.gcd j=0 ∨ i.gcd j=1 ∨ i.gcd j=2 ∨ i.gcd j=3) with h|h|h|h
  · rw [h,pow_zero] at u
    omega
  · exact h
  · rw [h] at u w
    exact (endpoint_no_squares hx F.lt F.same
      ⟨p^a,q^b,by rw [F.left,u],by rw [F.right,w]⟩).elim
  rw [h] at u w
  exact (no_cubes (by omega) (by omega) small (u.symm.trans F.ends.1)
    (w.symm.trans (by simpa using F.ends.2))).elim

end Frame
#print axioms Frame.coprime_ends
end ErdosWoods.Three.Benelux.Shared.Five
