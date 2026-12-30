import Three.BeneluxSeventhBothLarge
import Three.BeneluxSeventhBothEstimate

/-! # Correctness of the offset sieve for A ≥ 65537 -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both

private theorem inverse {u h A j : ℤ} (res : A%8=1) (odd : h%2=1)
    (eq : 172032*A=u+j*h) : j%65536=start u h := by
  have d : (8:ℤ)∣1-h^2 := by
    have r : (h^2)%8=1 := by
      rw [sq,Int.mul_emod]
      rcases (show h%8=1 ∨ h%8=3 ∨ h%8=5 ∨ h%8=7 by omega) with a|a|a|a <;> rw [a] <;> decide
    omega
  let b := h*(1+(1-h^2)+(1-h^2)^2+(1-h^2)^3+(1-h^2)^4+(1-h^2)^5)
  have t : (65536:ℤ)∣(1-h^2)^6 := (by decide : (65536:ℤ)∣8^6).trans (pow_dvd_pow_of_dvd d _)
  have r : (65536:ℤ)∣172032-172032*A := by omega
  have g : (65536:ℤ)∣(172032-u)*b-j := by
    obtain ⟨a,ha⟩ := r
    obtain ⟨c,hc⟩ := t
    refine ⟨a*b-c*j,?_⟩
    have w := congrArg (fun v => v*b) eq
    have y := congrArg (fun v => v*b) ha
    have l := congrArg (fun v => v*j) hc
    unfold b at *
    linarith only [w,y,l]
  simp only [start]
  rw [mul_assoc (172032-u)]
  exact Int.modEq_iff_dvd.mpr g


theorem wide {A u k h : ℤ} (ap : 65537≤A) (res : A%8=1)
    (lo : 2162125≤u) (hi : u≤2162820) (par : u%4=1 ∨ u%4=2)
    (odd : h%2=1) (bound : A<8*h) (ha : h∣A^2) (dv : h∣u^2)
    (mod : h∣172032*A-u) (dvd : k∣A^14)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k) : False := by
  have d : h.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0≤h),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact dv
  have f := large_at (by omega : 2162125≤u.toNat) (by omega)
  have ft : Turn.fourth (fun h => h%2 != 1 || decide (h<8193) || group u.toNat h)
      u.toNat 2 = true := by
    have par' : u.toNat%4=1 ∨ u.toNat%4=2 := by omega
    rcases par' with t|t <;> simpa [large,t] using f
  have t := Turn.fourth_at (by omega : 0<u.toNat) d ft
  have p : group u.toNat h.toNat = true := by
    simpa [show h.toNat%2=1 by omega,show ¬h.toNat<8193 by omega] using t
  rw [Int.toNat_of_nonneg (by omega : 0≤u),Int.toNat_of_nonneg (by omega : 0≤h)] at p
  obtain ⟨j,e⟩ := mod
  have eg : 172032*A=u+j*h := by rw [mul_comm j];omega
  have jp : 0≤j := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (show 0<h by omega)
    omega
  have jl : j<1376256 := by
    by_contra! large
    have := mul_le_mul_of_nonneg_right large (show 0≤h by omega)
    omega
  have jv := inverse res odd eg
  let a := (j/65536).toNat
  have ca : (a:ℤ)=j/65536 := by unfold a;omega
  have aj : start u h+a*65536=j := by omega
  unfold group at p
  have v := Sixth.block_at (show 0≤a by omega) (show a<0+21 by omega) p
  have dv : A^14+16*A^13-(polynomial A+2*u)^2∣8*A^14 := by
    rw [eq,sub_sub_cancel]
    exact mul_dvd_mul_left 8 dvd
  change probe u h (start u h+a*65536)=true at v
  dsimp only [probe] at v
  rw [aj,←eg,Int.mul_ediv_cancel_left _ (by decide : (172032:ℤ)≠0),
    Int.emod_eq_zero_of_dvd (dvd_mul_right _ _),
    Int.emod_eq_zero_of_dvd ha,Int.emod_eq_zero_of_dvd dv] at v
  simp [ap.not_gt] at v

#print axioms wide
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
