import Three.BeneluxLocator
import Three.BeneluxLocatorRecover

/-!
# Recovering the quotient for the fifth-power small primes

Write N = p¹⁰ n and V = p⁴³ C. The normalized congruence gives
h ∣ δ⁵ C + p⁷ n⁵. For w inverse to δ modulo h, the unique positive
representative up to h for C is h − (p⁷ (nw)⁵ mod h). The five scans
check this candidate directly against the divisibilities on V.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private def testFive (p δ n : Nat) : Bool :=
  let N := Nat.mul (Nat.pow p 10) n
  let h := Nat.add N δ
  let w := bif Nat.beq δ 1 then 1 else Nat.div (Nat.succ h) 2
  let C := Nat.sub h (Nat.mod (Nat.mul (Nat.pow p 7) (Nat.pow (Nat.mul n w) 5)) h)
  let V := Nat.mul (Nat.pow p 43) C
  !Nat.beq (Nat.mod (Nat.pow N 9) (Nat.pow V 2)) 0 ||
    Nat.beq (Nat.mod (Nat.pow N 4) V) 0

private theorem dyad : scan (testFive 2 1) 1 1 8 = true := by decide +kernel
private theorem trit1 : scan (testFive 3 1) 1 1 9 = true := by decide +kernel
private theorem trit2 : scan (testFive 3 2) 1 1 9 = true := by decide +kernel
private theorem quint1 : scan (testFive 5 1) 1 1 7 = true := by decide +kernel
private theorem quint2 : scan (testFive 5 2) 1 1 7 = true := by decide +kernel

private theorem passed {n h δ p : ℕ} (choice : δ=1 ∨ δ=2)
    (hn : p^10*n+δ=h) (sh : h<2^35) (np : 0<p^10*n)
    (cases : (p=2 ∧ δ=1 ∧ h<2^23) ∨ (p=3 ∧ h<2^29) ∨ p=5) :
    testFive p δ n = true := by
  rcases cases with ⟨rfl,rfl,lt⟩|⟨rfl,lt⟩|rfl
  · exact at_center dyad (by omega) (by omega)
  · rcases choice with rfl | rfl
    · exact at_center trit1 (by omega) (by omega)
    · exact at_center trit2 (by omega) (by omega)
  · rcases choice with rfl | rfl
    · exact at_center quint1 (by omega) (by omega)
    · exact at_center quint2 (by omega) (by omega)

theorem five_scan {X V N h δ p : ℕ} (choice : δ=1 ∨ δ=2) (cp : h.Coprime δ)
    (form : δ*V+N=h*X^2) (hn : N+δ=h) (dv : p^43∣V) (dx : p^5∣X)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) (sx : X^2≤p^43) (sh : h<2^35)
    (vp : 0<V) (np : 0<N)
    (cases : (p=2 ∧ δ=1 ∧ h<2^23) ∨ (p=3 ∧ h<2^29) ∨ p=5) : False := by
  have dn : p^10∣N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 10≤43)).trans dv) δ)).mpr
    rw [form,show p^10=(p^5)^2 by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  have co : h.Coprime (p^43) := by
    have cn : h.Coprime N := by
      rw [←hn,Nat.coprime_add_self_left] at cp
      rw [←hn,add_comm,Nat.coprime_add_self_left]
      exact cp.symm
    exact (cn.of_dvd_right ((dvd_pow_self p (by decide : 10≠0)).trans dn)).pow_right _
  obtain ⟨n,rfl⟩ := dn
  obtain ⟨C,rfl⟩ := dv
  have pos : 0<C := Nat.pos_of_mul_pos_left vp
  have small : C≤h := by
    by_contra! b
    have t := (Nat.mul_le_mul b.le sx).trans (Nat.le_mul_of_pos_left (C*p^43)
      (show 0<δ by omega))
    rw [mul_comm C] at t
    omega
  let w := bif Nat.beq δ 1 then 1 else Nat.div (Nat.succ h) 2
  have inv : δ*w≡1 [MOD h] := by
    rcases choice with rfl|rfl
    · exact Nat.ModEq.refl _
    have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
    have eq : 2*w=h+1 := by change 2*((h+1)/2)=h+1;omega
    rw [eq];simp [Nat.ModEq]
  have power : h∣δ^5*C+p^7*n^5 := recover_power 2 hn
    (by rw [form];exact dvd_mul_right _ _) (M:=p^43) rfl (by ring) co
  have found : h-p^7*(n*w)^5%h=C := by
    apply recover_small _ pos small
    have c := ((inv.pow 5).mul_right C).add_right (p^7*(n*w)^5)
    rw [one_pow,one_mul] at c
    apply (c.dvd_iff (dvd_refl h)).mp
    rw [show (δ*w)^5*C+p^7*(n*w)^5=(δ^5*C+p^7*n^5)*w^5 by ring]
    exact dvd_mul_of_dvd_left power _
  have run := passed choice hn sh np cases
  subst h
  let v := p^43*((p^10*n+δ)-(p^7*(n*w)^5%(p^10*n+δ)))
  have ve : v=p^43*C := by unfold v;rw [found]
  change (!Nat.beq ((p^10*n)^9%(v^2)) 0 || Nat.beq ((p^10*n)^4%v) 0) = true at run
  rw [ve,Nat.mod_eq_zero_of_dvd sq] at run
  apply fresh
  simp only [Nat.beq_refl,Bool.not_true,Bool.false_or,Nat.beq_eq] at run
  exact Nat.dvd_of_mod_eq_zero run

#print axioms five_scan

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
