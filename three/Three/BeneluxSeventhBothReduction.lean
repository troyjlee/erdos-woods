import Three.BeneluxSeventhBounds
import Three.BeneluxTurnLimits

/-! # Controlling the seventh-degree offset by a divisor of A² -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both

private theorem hbound {A z k : ℤ} (ap : 129≤A) (dvd : k∣A^14)
    (eq : z^2=A^14+16*A^13-8*k) :
    |k| ≤ ((Int.gcd (A^2) z : ℕ):ℤ)^7 := by
  have d : k ∣ z^4 := by
    rw [show 4=2*2 by decide, pow_mul,eq]
    obtain ⟨w,hw⟩ := dvd
    refine ⟨w*(A^14+32*A^13+256*A^12)-16*(A^14+16*A^13)+64*k,?_⟩
    linarith only [congrArg (fun v => v*(A^14+32*A^13+256*A^12)) hw]
  have v : k.natAbs ∣ ((A^2).gcd z)^7 := by
    rw [←Int.pow_gcd_pow]
    apply Int.dvd_gcd
    · rw [←pow_mul,Int.natAbs_dvd];exact dvd
    rw [show 7=4+3 by decide,pow_add,Int.natAbs_dvd]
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

private theorem residue {A u k : ℤ} (res : A%8=1) (dvd : k∣A^14)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k) :
    u%4=1 ∨ u%4=2 := by
  have r : A^2 ≡ 1 [ZMOD 16] := by
    obtain ⟨a,h⟩ : (8:ℤ) ∣ A-1 := by omega
    rw [Int.modEq_iff_dvd]
    refine ⟨-a*(4*a+1),?_⟩
    rw [show A=1+8*a by omega];ring
  have t : A^14%16=1 := by
    have e := r.pow 7
    rw [←pow_mul,one_pow] at e
    exact e
  have ok : k%2=1 := by
    by_contra h
    have := dvd_trans (by omega : 2∣k) dvd
    omega
  have m : polynomial A%8=1 := by
    have a := (show A ≡ 1 [ZMOD 8] from res).pow 7
    rw [one_pow] at a
    have g : A^7%8=1 := a
    unfold polynomial
    omega
  obtain ⟨c,hc⟩ : (8:ℤ)∣polynomial A-1 := by omega
  obtain ⟨w,hw⟩ : (4:ℤ)∣u-u%4 := by omega
  have p : ((1+2*(u%4))^2)%16=9 := by
    have s : (16:ℤ)∣(polynomial A+2*u)^2-(1+2*(u%4))^2 := by
      refine ⟨(c+w)*(1+2*(u%4)+4*(c+w)),?_⟩
      have e : polynomial A+2*u=1+2*(u%4)+8*(c+w) := by omega
      rw [e];ring
    omega
  by_contra! bad
  rcases (show u%4=0 ∨ u%4=3 by omega) with b|b <;> rw [b] at p <;> contradiction

theorem gcd_reduction {A u k : ℤ} (ap : 129≤A) (res : A%8=1) (dvd : k∣A^14)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k) :
    (u%4=1 ∨ u%4=2) ∧ ∃ h : ℤ, 0≤h ∧ h%2=1 ∧ h∣A^2 ∧ h∣u^2 ∧ h∣172032*A-u ∧ |k|≤h^7 := by
  let h : ℤ := (A^2).gcd (polynomial A+2*u)
  have ha : h∣A^2 := Int.gcd_dvd_left _ _
  have hz : h∣polynomial A+2*u := Int.gcd_dvd_right _ _
  have b := hbound ap dvd eq
  have odd : h%2=1 := by
    by_contra he
    have z := dvd_trans (show 2∣h by omega) ha
    rw [sq] at z
    have f : A*A%2=1 := by rw [Int.mul_emod,show A%2=1 by omega];decide
    omega
  have he : h∣2*(172032*A-u) := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (A^5+8*A^4-32*A^3+256*A^2-2560*A+28672)) hz using 1
    unfold polynomial
    ring
  have d : h∣172032*A-u := by
    obtain ⟨c,e⟩ : (2:ℤ) ∣ h-1 := by omega
    convert dvd_sub (dvd_mul_right h (172032*A-u)) (dvd_mul_of_dvd_left he c) using 1
    linarith only [congrArg (fun v => v*(172032*A-u)) e]
  have du : h∣u^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (172032^2)) (dvd_mul_of_dvd_left d (172032*A+u)) using 1
    ring
  exact ⟨residue res dvd eq,h,by unfold h;positivity,odd,ha,du,d,b⟩

#print axioms gcd_reduction
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
