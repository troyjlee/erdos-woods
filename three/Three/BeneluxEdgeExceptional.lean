import Three.BeneluxEndpointSix

/-!
# The two exceptional right endpoint tests for seventh powers

For the linear cofactor B = 63x + 64, cancellation gives B ∣ (x+2)⁶.
Since gcd(B,x+2) divides 62, B divides 62⁶. Check all 49 divisors.
The point at x = 14087359 passes the gap test but adds the prime 1493
on the left. The separate point (x,s) = (1006,1623) adds the prime 5.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private theorem divisors {x y B : ℕ} (r : x+2∣y+2) (e : (x+2)^7 = (y+2)*B)
    (line : B = 63*x+64) : ∃ i j : Fin 7, B = 2^i.val*31^j.val := by
  obtain ⟨w,h⟩ := r
  have d : B ∣ (x+2)^6 := by
    refine ⟨w,Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2) ?_⟩
    rw [←pow_succ',e,h]
    ring
  have g : B.gcd (x+2) ∣ 62 := by
    have b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right B (x+2)) 63
    rw [show 63*(x+2) = B+62 by omega] at b
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr b
  have div : B ∣ 2^6*31^6 := (gcd_power (by decide) d).trans (pow_dvd_pow_of_dvd g 6)
  obtain ⟨u,v,du,dv,f⟩ := Nat.dvd_mul.mp div
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 31)).mp dv
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,f.symm⟩

set_option maxHeartbeats 800000 in
private theorem table : ∀ i j : Fin 7,
    let B := 2^i.val*31^j.val
    let x := (B-64)/63
    let y := (x+2)^7/B-2
    B = 63*x+64 → 1000 ≤ x → (x+2)^7=(y+2)*B →
      x*(x+1)*(x+2) ∣ 2*(y-x) → (1493 ∣ y → 1493 ∣ x) → False := by
  decide +kernel

private theorem left_test {x y p : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors) (hp : p.Prime)
    (d : p∣y) : p∣x := by
  have h : x.primeFactors = y.primeFactors := same 0 (by decide)
  exact Nat.dvd_of_mem_primeFactors (h.symm.subset (hp.mem_primeFactors d (by omega)))

theorem linear {x y B s : ℕ} (hx : 1000≤x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (r : x+2∣y+2)
    (e : (x+2)^7 = (y+2)*B) (line : B = 63*x+64) : False := by
  obtain ⟨i,j,h⟩ := divisors r e line
  have t := table i j
  dsimp only at t
  rw [←h,show (B-64)/63=x by omega,Nat.div_eq_of_eq_mul_left (by omega) e,
    Nat.add_sub_cancel] at t
  exact t line hx e ⟨s,gap⟩ (left_test lt same (by decide +kernel))

theorem small {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (u : x=1006) (v : s=1623) : False := by
  subst x s
  have test := left_test lt same (by decide : Nat.Prime 5)
  omega

#print axioms linear
#print axioms small
end ErdosWoods.Three.Benelux.Dividing.Edge
