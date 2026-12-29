import Three.BeneluxCenterSeven

/-!
# The endpoint sixth-power cofactors of slope 31

At either endpoint b, cancelling a copy of b shows that the cofactor
divides b⁵. Its gcd with b divides 30, so it divides 30⁵. Of these
216 divisors, the gap test leaves three possibilities on the left and
none on the right. The primes 13 and 331 dispose of the three.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing

private theorem thirty_divisors {n N B : ℕ} (hn : 0 < n) (l : n ∣ N)
    (e : n^6 = N*B) (line : B = 31*n+30 ∨ 31*n = B+30) :
    ∃ i j k : Fin 6, B = 2^i.val*3^j.val*5^k.val := by
  obtain ⟨t,rfl⟩ := l
  have h : B ∣ n^5 := by
    refine ⟨t,Nat.eq_of_mul_eq_mul_left hn ?_⟩
    rw [←pow_succ',e]
    ring
  have g : B.gcd n ∣ 30 := by
    have a := Nat.gcd_dvd_left B n
    have b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right B n) 31
    rcases line with f|f
    · exact (Nat.dvd_add_iff_right b).mpr (f ▸ a)
    exact (Nat.dvd_add_iff_right a).mpr (f ▸ b)
  have div : B ∣ 2^5*3^5*5^5 := (gcd_power (by decide) h).trans (pow_dvd_pow_of_dvd g 5)
  obtain ⟨u,v,du,dv,f⟩ := Nat.dvd_mul.mp div
  obtain ⟨a,b,da,db,h'⟩ := Nat.dvd_mul.mp du
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp db
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp dv
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩,by dsimp;rw [h',f]⟩

private def Pass (x y : ℕ) : Prop :=
  1 < x ∧ x*(x+1)*(x+2) ∣ 2*(y-x) ∧ x*(x+1)*(x+2)*218 ≤ 2*(y-x) ∧
  (13 ∣ y+2 → 13 ∣ x+2) ∧ (331 ∣ y+1 → 331 ∣ x+1)

private theorem pass {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (lo : 218 ≤ s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) : Pass x y := by
  have test (p i : ℕ) (hp : p.Prime) (hi : i<3) (dv : p ∣ y+i) : p ∣ x+i :=
    Nat.dvd_of_mem_primeFactors ((same i hi).symm.subset (hp.mem_primeFactors dv (by omega)))
  exact ⟨hx,⟨s,gap⟩,(Nat.mul_le_mul_left _ lo).trans_eq gap.symm,
    test 13 2 (by decide) (by decide),test 331 1 (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 800000 in
private theorem table : ∀ i j k : Fin 6,
    let B := 2^i.val*3^j.val*5^k.val
    let u := (B-30)/31
    let v := (B-32)/31
    (B = 31*u+30 → ¬Pass u (u^6/B)) ∧ (B = 31*v+32 → ¬Pass v ((v+2)^6/B-2)) := by
  unfold Pass
  decide +kernel

theorem thirty_left {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (lo : 218 ≤ s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (l : x ∣ y) (e : x^6 = y*(31*x+30)) : False := by
  obtain ⟨i,j,k,h⟩ := thirty_divisors (by omega) l e (.inl rfl)
  have t := (table i j k).1
  rw [←h,show (31*x+30-30)/31=x by omega,Nat.div_eq_of_eq_mul_left (by omega) e] at t
  exact t rfl (pass hx lt same lo gap)

theorem thirty_right {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (lo : 218 ≤ s) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (r : x+2 ∣ y+2) (e : (x+2)^6 = (y+2)*(31*x+32)) : False := by
  obtain ⟨i,j,k,h⟩ := thirty_divisors (by omega) r e (.inr (by omega))
  have t := (table i j k).2
  rw [←h,show (31*x+32-32)/31=x by omega,Nat.div_eq_of_eq_mul_left (by omega) e,
    Nat.add_sub_cancel] at t
  exact t rfl (pass hx lt same lo gap)

#print axioms thirty_left
#print axioms thirty_right
end ErdosWoods.Three.Benelux.Dividing
