import Three.BeneluxSixthBarrier

/-!
# The error term at exponent 23

The error is no longer necessarily divisible by A. The gcd with
A² controls the size of the error as well as the offset modulo
that gcd. The parity condition excludes the constant offset 172032.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private theorem hbound {A z k : ℤ} (ap : 129≤A) (dvd : k∣A^12)
    (eq : z^2=A^12+16*A^11-8*k) :
    |k| ≤ ((Int.gcd (A^2) z : ℕ):ℤ)^6 := by
  have d : k ∣ z^4 := by
    rw [show 4=2*2 by decide, pow_mul,eq]
    obtain ⟨w,hw⟩ := dvd
    refine ⟨w*(A^12+32*A^11+256*A^10)-16*(A^12+16*A^11)+64*k,?_⟩
    linarith only [congrArg (fun v => v*(A^12+32*A^11+256*A^10)) hw]
  have v : k.natAbs ∣ ((A^2).gcd z)^6 := by
    rw [←Int.pow_gcd_pow]
    apply Int.dvd_gcd
    · rw [←pow_mul,Int.natAbs_dvd];exact dvd
    rw [show 6=4+2 by decide,pow_add,Int.natAbs_dvd]
    exact dvd_mul_of_dvd_left d _
  have nz : (A^2).gcd z ≠ 0 := by
    intro n
    have q := Int.gcd_dvd_left (A^2) z
    rw [n,Nat.cast_zero,zero_dvd_iff] at q
    exact (show 0<A^2 by nlinarith).ne' q
  have r := Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero nz)) v
  have t := Int.ofNat_le.mpr r
  rw [Nat.cast_pow,Int.natCast_natAbs] at t
  exact t

private theorem residue {A u k : ℤ} (res : A%8=1) (dvd : k∣A^12)
    (eq : (polynomial A-2*u)^2=A^12+16*A^11-8*k) :
    2≤u%4 := by
  have r : A^2 ≡ 1 [ZMOD 16] := by
    obtain ⟨a,h⟩ : (8:ℤ) ∣ A-1 := by omega
    rw [Int.modEq_iff_dvd]
    refine ⟨-a*(4*a+1),?_⟩
    rw [show A=1+8*a by omega];ring
  have t : A^12%16=1 := by
    have e := r.pow 6
    rw [←pow_mul,one_pow] at e
    exact e
  have ok : k%2=1 := by
    by_contra h
    have := dvd_trans (by omega : 2∣k) dvd
    omega
  have m : polynomial A%8=1 := by
    have a := (show A ≡ 1 [ZMOD 8] from res).pow 6
    rw [one_pow] at a
    have g : A^6%8=1 := a
    unfold polynomial
    omega
  obtain ⟨c,hc⟩ : (8:ℤ)∣polynomial A-1 := by omega
  obtain ⟨w,hw⟩ : (4:ℤ)∣u-u%4 := by omega
  have p : ((1-2*(u%4))^2)%16=9 := by
    have s : (16:ℤ)∣(polynomial A-2*u)^2-(1-2*(u%4))^2 := by
      refine ⟨(c-w)*(1-2*(u%4)+4*(c-w)),?_⟩
      have e : polynomial A-2*u=1-2*(u%4)+8*(c-w) := by omega
      rw [e];ring
    omega
  by_contra! bad
  rcases (show u%4=0 ∨ u%4=1 by omega) with b|b <;> rw [b] at p <;> contradiction

theorem gcd_reduction {A u k : ℤ} (ap : 129≤A) (res : A%8=1) (dvd : k∣A^12)
    (eq : (polynomial A-2*u)^2=A^12+16*A^11-8*k) :
    2≤u%4 ∧ ∃ h : ℤ, 0≤h ∧ h%2=1 ∧ h∣A^2 ∧ h∣u^2 ∧ h∣14336*A-u ∧ |k|≤h^6 := by
  let h : ℤ := (A^2).gcd (polynomial A-2*u)
  have ha : h∣A^2 := Int.gcd_dvd_left _ _
  have hz : h∣polynomial A-2*u := Int.gcd_dvd_right _ _
  have b := hbound ap dvd eq
  have odd : h%2=1 := by
    by_contra he
    have z := dvd_trans (show 2∣h by omega) ha
    rw [sq] at z
    have f : A*A%2=1 := by rw [Int.mul_emod,show A%2=1 by omega];decide
    omega
  have he : h∣2*(14336*A-u) := by
    convert dvd_sub hz (dvd_mul_of_dvd_left ha (A^4+8*A^3-32*A^2+256*A-2560)) using 1
    unfold polynomial
    ring
  have d : h∣14336*A-u := by
    obtain ⟨c,e⟩ : (2:ℤ) ∣ h-1 := by omega
    convert dvd_sub (dvd_mul_right h (14336*A-u)) (dvd_mul_of_dvd_left he c) using 1
    linarith only [congrArg (fun v => v*(14336*A-u)) e]
  have du : h∣u^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (14336^2)) (dvd_mul_of_dvd_left d (14336*A+u)) using 1
    ring
  exact ⟨residue res dvd eq,h,by unfold h;positivity,odd,ha,du,d,b⟩

#print axioms gcd_reduction
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
