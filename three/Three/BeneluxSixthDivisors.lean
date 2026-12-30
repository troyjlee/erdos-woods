import Three.BeneluxSixthSmall
import Three.BeneluxSixthLarge

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
open Fifth Turn

private theorem test_small {a u : ℕ} (ap : 129≤a) (r : a%8=1) (al : a<16385)
    (lo : 154000≤u) (hi : u≤173400) (d : a∣u^2) : check u a = true := by
  have test := block_at (i:=(a-129)/8) (by omega) (by omega) small_checked
  rw [show 129+8*((a-129)/8)=a by omega] at test
  let g := a.gcd u
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gu : g∣u := Nat.gcd_dvd_right _ _
  have ag : a∣g^2 := by
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) d
  have h := divides_at (by omega : 0<a) gd test
  simp only [multiples,Nat.mod_eq_zero_of_dvd ag,bne_self_eq_false,Bool.false_or] at h
  have q : u/g≤173400/g := Nat.div_le_div_right hi
  have f := block_at (i:=u/g) (Nat.div_le_div_right lo) (by omega) h
  rwa [Nat.mul_div_cancel' gu] at f

theorem exclusion {A u : ℤ} (ap : 129≤A) (res : A%8=1)
    (lo : 154000≤u) (hi : u≤173400) (sharp : 16385≤A → 171730≤u ∧ u≤172190)
    (dv : A∣u^2) : ¬ A^12+16*A^11-(polynomial A-2*u)^2 ∣ 8*A^12 := by
  have m : A.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact dv
  have t : check u.toNat A.toNat = true := by
    by_cases l : A<16385
    · exact test_small (by omega) (by omega) (by omega) (by omega) (by omega) m
    obtain ⟨a,b⟩ := sharp (by omega)
    have h := block_at (i:=u.toNat) (by omega) (by omega) large_checked
    have k := fourth_at (by omega : 0<u.toNat) m h
    simpa [show ¬A.toNat<16385 by omega,show A.toNat%8=1 by omega] using k
  unfold check at t
  rw [Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)] at t
  intro div
  rw [Int.emod_eq_zero_of_dvd div] at t
  contradiction

#print axioms exclusion
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
