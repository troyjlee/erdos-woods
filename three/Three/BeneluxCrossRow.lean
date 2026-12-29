import Three.BeneluxCrossOdd

/-!
# Restrict the odd forward quotient at a crossed endpoint

The restriction is symmetric in the endpoint positions. If an even
valuation ≥ 4 occurs in the smaller triple, the opposite endpoint
of the larger triple cannot saturate an odd cap with quotient 3, 5
or 7 modulo 8. At cap three, saturation is automatic.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cross

private theorem reduced {b v L e : ℕ} (h : b^e = v*L)
    (hv : v%8 = 1 ∨ v%8 = 7) (hb : b%8 = v%8) (he : Odd e) :
    L%8 = 1 := by
  obtain ⟨m,hm⟩ := he
  have a : v^2%8 = 1 := by
    rw [Nat.pow_mod]
    rcases hv with u | u <;> rw [u]
  have t : b^e%8 = v%8 := by
    rw [Nat.pow_mod, hb, ←Nat.pow_mod, hm, pow_succ, pow_mul,
      Nat.mul_mod, Nat.pow_mod, a, one_pow, show 1%8 = 1 by decide, one_mul, Nat.mod_mod]
  rw [h,Nat.mul_mod] at t
  have := Nat.mod_lt L (by decide : 0 < 8)
  rcases hv with u | u <;> rw [u] at t <;> omega

theorem quotient {x y i j r u v e L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (sep : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (ex : x+i = 2^r*u) (ey : y+j = 2^e*v) (hu : u%2 = 1) (hv : v%2 = 1)
    (hr : 4 ≤ r) (he : 3 ≤ e) (pr : Even r) (pe : Odd e)
    (eq : (x+j)^e = (y+j)*L) :
    (v%8 = if i=0 then 1 else 7) ∧ L%8 = 1 := by
  have d : 16 ∣ x+i := by
    rw [ex]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hr) _
  have f : 8 ∣ y+j := by
    rw [ey]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 he) _
  have b : x+j = 2*((x+j)/2) := by omega
  have w : ((x+j)/2)^e = v*L := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e)
    rw [←mul_pow,←b,eq,ey,mul_assoc]
  have p : v%8 = if i=0 then 1 else 7 := by
    rcases sep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (odd_parts hx hy same (by omega) (by omega) ex ey hu hv).2.2.1 pr pe
    · exact (odd_parts hy hx (fun k hk => (same k hk).symm)
        (by omega) (by omega) ey ex hv hu).2.2.2 pe pr
  refine ⟨p, reduced w ?_ ?_ pe⟩ <;> split at p <;> omega

theorem cube_quotient {x y i j r u L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (hi : i < 3) (hj : j < 3) (sep : i+2=j ∨ j+2=i)
    (sq : y+i ∣ (x+i)^2) (cube : (x+j)^3 = (y+j)*L)
    (cross : x%8 ≠ y%8)
    (ex : x+i = 2^r*u) (hu : u%2 = 1) (pr : Even r) :
    (y%64 = if i=0 then 6 else 56) ∧ L%8 = 1 := by
  have q := crossed_square_cube hx hy same hi hj sep sq ⟨L,cube⟩ cross
  have hr : 4 ≤ r := by
    have := Nat.even_iff.mp pr
    by_contra bad
    have z : r=0 ∨ r=2 := by omega
    rcases z with rfl | rfl <;> norm_num at ex <;> omega
  obtain ⟨rv,rl⟩ := quotient (v:=(y+j)/8) hx hy same (by omega) ex
    (by omega) hu (by omega) hr (by decide) pr (by decide) cube
  exact ⟨by split at rv <;> split <;> omega, rl⟩

#print axioms quotient
#print axioms cube_quotient

/-- With a saturated seventh-power endpoint the central square or cube
quotient is fixed modulo 1024 as soon as the opposite valuation is
even and at least ten. The seventh-power endpoint is j. -/
theorem middle_row {x y i j r u v L n M : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (sep : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (ex : x+i = 2^r*u) (ey : y+j = 2^7*v) (hu : u%2 = 1) (hv : v%2 = 1)
    (hr : 10 ≤ r) (pr : Even r) (eq : (x+j)^7 = (y+j)*L)
    (hn : n=2 ∨ n=3) (center : (x+1)^n = (y+1)*M) :
    L%8 = 1 ∧ M%1024 = if i=2 ∧ n=2 then 129 else 895 := by
  have d : 1024 ∣ x+i := by
    rw [ex]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hr) _
  obtain ⟨p,z⟩ := quotient hx hy same sep ex ey hu hv (by omega) (by decide) pr (by decide) eq
  have h := congrArg (fun k : ℕ => k%1024) center
  change (x+1)^n%1024 = (y+1)*M%1024 at h
  rw [Nat.pow_mod, Nat.mul_mod (y+1) M] at h
  refine ⟨z, ?_⟩
  split at p
  · rw [show (x+1)%1024 = 1 by omega, show (y+1)%1024 = 127 by omega,
      one_pow, show 1%1024 = 1 by decide] at h
    split <;> omega
  rw [show (x+1)%1024 = 1023 by omega, show (y+1)%1024 = 897 by omega] at h
  rcases hn with rfl | rfl
  · rw [show 1023^2%1024 = 1 by decide] at h
    split <;> omega
  · rw [show 1023^3%1024 = 1023 by decide] at h
    split <;> omega

#print axioms middle_row

/-- Modulo four, the endpoint restriction holds without any
assumption on the parity of r. -/
theorem quotient_four {x y i j r u v e L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (sep : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (ex : x+i = 2^r*u) (ey : y+j = 2^e*v) (hu : u%2 = 1) (hv : v%2 = 1)
    (hr : 3 ≤ r) (he : 3 ≤ e) (pe : Odd e)
    (eq : (x+j)^e = (y+j)*L) :
    (v%4 = if i=0 then 1 else 3) ∧ L%4 = 1 := by
  have d : 8 ∣ x+i := by
    rw [ex]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hr) _
  have f : 8 ∣ y+j := by
    rw [ey]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 he) _
  have b : x+j = 2*((x+j)/2) := by omega
  have w : ((x+j)/2)^e = v*L := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e)
    rw [←mul_pow,←b,eq,ey,mul_assoc]
  have p : v%4 = if i=0 then 1 else 3 := by
    rcases sep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (odd_parts hx hy same (by omega) (by omega) ex ey hu hv).2.1
    · exact (odd_parts hy hx (fun k hk => (same k hk).symm)
        (by omega) (by omega) ey ex hv hu).1
  refine ⟨p, ?_⟩
  have a : v^2%4 = 1 := by
    rw [Nat.pow_mod]
    split at p <;> rw [p]
  have t : ((x+j)/2)^e%4 = v%4 := by
    obtain ⟨m,hm⟩ := pe
    rw [Nat.pow_mod, show (x+j)/2%4 = v%4 by split at p <;> omega,
      ←Nat.pow_mod, hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
      a, one_pow, show 1%4 = 1 by decide, one_mul, Nat.mod_mod]
  rw [w,Nat.mul_mod] at t
  split at p <;> rw [p] at t <;> omega

/-- Modulo 512 at a saturated seventh-power endpoint, both odd
and even opposite valuations are covered. -/
theorem middle_row_512 {x y i j r u v L n M : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (sep : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (ex : x+i = 2^r*u) (ey : y+j = 2^7*v) (hu : u%2 = 1) (hv : v%2 = 1)
    (hr : 9 ≤ r) (eq : (x+j)^7 = (y+j)*L)
    (hn : n=2 ∨ n=3) (center : (x+1)^n = (y+1)*M) :
    L%4 = 1 ∧ M%512 = if i=2 ∧ n=2 then 129 else 383 := by
  have d : 512 ∣ x+i := by
    rw [ex]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hr) _
  obtain ⟨p,z⟩ := quotient_four hx hy same sep ex ey hu hv (by omega) (by decide) (by decide) eq
  have h := congrArg (fun k : ℕ => k%512) center
  change (x+1)^n%512 = (y+1)*M%512 at h
  rw [Nat.pow_mod, Nat.mul_mod (y+1) M] at h
  refine ⟨z, ?_⟩
  split at p
  · rw [show (x+1)%512 = 1 by omega, show (y+1)%512 = 127 by omega,
      one_pow, show 1%512 = 1 by decide] at h
    split <;> omega
  rw [show (x+1)%512 = 511 by omega, show (y+1)%512 = 385 by omega] at h
  rcases hn with rfl | rfl
  · rw [show 511^2%512 = 1 by decide] at h
    split <;> omega
  · rw [show 511^3%512 = 511 by decide] at h
    split <;> omega

/-- The crossed square/cube pair alone, without any reverse cap,
forces the cube quotient to be one modulo four. -/
theorem cube_row {x y i j L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (hi : i < 3) (hj : j < 3) (sep : i+2=j ∨ j+2=i)
    (sq : y+i ∣ (x+i)^2) (cube : (x+j)^3 = (y+j)*L)
    (cross : x%8 ≠ y%8) :
    (y%32 = if i=0 then 6 else 24) ∧ L%4 = 1 := by
  have q := crossed_square_cube hx hy same hi hj sep sq ⟨L,cube⟩ cross
  obtain ⟨r,u,hu,ex⟩ := Nat.exists_eq_two_pow_mul_odd (show x+i ≠ 0 by omega)
  have hu' := Nat.odd_iff.mp hu
  have hr : 3 ≤ r := by
    by_contra bad
    have z : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases z with rfl | rfl | rfl <;> norm_num at ex <;> omega
  obtain ⟨rv,rl⟩ := quotient_four (v:=(y+j)/8) hx hy same (by omega) ex
    (by omega) hu' (by omega) hr (by decide) (by decide) cube
  exact ⟨by split at rv <;> split <;> omega, rl⟩

#print axioms cube_row
#print axioms quotient_four
#print axioms middle_row_512
end ErdosWoods.Three.Benelux.Cross
