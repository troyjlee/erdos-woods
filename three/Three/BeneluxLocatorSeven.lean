import Three.BeneluxLocator
import Three.BeneluxLocatorRecover

/-!
# Recovering the quotient at the seventh power of two

Write N = 2¹⁴ n, V = 2⁶⁰ C. Since N ≡ −1 modulo h, the relation
h ∣ V + N gives h ∣ V + N⁵, hence h ∣ C + 1024 n⁵. The height
bound gives 0 < C ≤ h, so n determines the unique possible C. We
test that value against both divisibilities on the full range.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private def testSeven (n : Nat) : Bool :=
  let N := Nat.mul 16384 n
  let h := Nat.succ N
  let C := Nat.sub h (Nat.mod (Nat.mul 1024 (Nat.pow n 5)) h)
  let V := Nat.mul 1152921504606846976 C
  !Nat.beq (Nat.mod (Nat.pow N 9) (Nat.pow V 2)) 0 ||
    Nat.beq (Nat.mod (Nat.pow N 4) V) 0

private theorem table : scan testSeven 1 1 11 = true := by decide +kernel

theorem seven {X V N h : ℕ} (form : V+N=h*X^2) (hn : N+1=h)
    (dv : 2^60∣V) (dx : 2^7∣X) (sq : V^2∣N^9) (fresh : ¬V∣N^4)
    (sx : X≤2^30) (sh : h<2^30) (vp : 0<V) (np : 0<N) : False := by
  have dn : 16384∣N := (Nat.dvd_add_right ((show 16384∣(2:ℕ)^60 by decide).trans dv)).mp
    (by rw [form]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _)
  have co : h.Coprime (2^60) := by
    apply Nat.Coprime.pow_right
    have nh : h.Coprime N := by rw [←hn,add_comm,Nat.coprime_add_self_left];simp
    exact nh.of_dvd_right ((show 2∣16384 by decide).trans dn)
  obtain ⟨n,en⟩ := dn
  obtain ⟨C,ec⟩ := dv
  have sm : C≤h := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(2:ℕ)^60)
    rw [←ec,mul_comm _ h]
    exact (Nat.le_add_right V N).trans (form.trans_le (Nat.mul_le_mul_left h
      (Nat.pow_le_pow_left sx 2)))
  have d := recover_power 2 hn (by rw [one_mul,form];exact dvd_mul_right _ _) ec
    (show N^5=2^60*(1024*n^5) by rw [en,mul_pow];ring) co
  rw [one_pow,one_mul] at d
  have r := recover_small d (Nat.pos_of_mul_pos_left (ec ▸ vp)) sm
  have ok := at_center (z:=n) table (by omega) (by omega)
  let y := 16384*n
  let v := 2^60*((y+1)-(1024*n^5)%(y+1))
  have ve : v=V := by unfold v y;rw [←en,hn,r,ec]
  have ye : y=N := en.symm
  change (!Nat.beq (y^9%(v^2)) 0 || Nat.beq (y^4%v) 0)=true at ok
  have no : Nat.beq (N^4%V) 0=false := by
    rw [Bool.eq_false_iff,Ne,Nat.beq_eq]
    exact fun z => fresh (Nat.dvd_of_mod_eq_zero z)
  rw [ve,ye,Nat.mod_eq_zero_of_dvd sq,no] at ok
  contradiction

#print axioms seven

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
