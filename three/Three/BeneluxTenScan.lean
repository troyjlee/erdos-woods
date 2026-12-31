import Three.BeneluxTenCenters
import Three.BeneluxLocatorRecover
import Three.BeneluxLocatorSound

/-!
# Excluding the small primes under the strict cap of ten

At the even prime, coprimality forces shift one, and X¹⁰ is a multiple
of 2³⁵. For the odd primes X² ≤ p³⁵ allows the reverse calculation.
Writing N = p⁸ n and V = p³⁵ C gives h ∣ δ⁵ C + p⁵ n⁵ with 0 < C ≤ h.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private theorem ten_bad {V N : ℕ} (sq : V^2∣N^9) (fresh : ¬V∣N^4) :
    tenClear N V=false := by
  have no : Nat.beq (N^4%V) 0=false := by
    rw [Bool.eq_false_iff,Ne,Nat.beq_eq]
    exact fun z => fresh (Nat.dvd_of_mod_eq_zero z)
  change (!Nat.beq (N^9%V^2) 0 || Nat.beq (N^4%V) 0)=false
  rw [Nat.mod_eq_zero_of_dvd sq,no]
  rfl

private theorem ten_even {X V N h : ℕ} (large : 1000<X)
    (form : V+N=h*X^2) (hn : N+1=h) (dv : 2^35∣V) (dx : 2^4∣X)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) (sx : X<2^24) (sh : h<2^27)
    (np : 0<N) : False := by
  have gone : 2^35∣(X^2)^5 := by
    rw [←pow_mul]
    exact (pow_dvd_pow 2 (by decide : 35≤4*(2*5))).trans
      (by rw [pow_mul];exact pow_dvd_pow_of_dvd dx _)
  have c : N≡(N+1)*X^2 [MOD 2^35] := by
    rw [hn,←form]
    simpa only [zero_add] using ((Nat.modEq_zero_iff_dvd.mpr dv).add_right N).symm
  have found := locate c gone (by omega)
  rw [one_mul] at found
  obtain ⟨z,xz⟩ := dx
  have run := at_center (z:=z) ten_two (by omega) (by omega)
  let u := (16*z)^2
  let n := u*(u+1)*(u^2+1)%34359738368
  have en : n=N := by rw [xz] at found;exact found
  have eu : u=X^2 := by rw [xz];rfl
  change (bif Nat.ble 134217728 n then true else Nat.beq n 0 ||
    tenClear n ((n+1)*u-n))=true at run
  have hi : Nat.ble 134217728 N=false := by rw [Bool.eq_false_iff,Ne,Nat.ble_eq];omega
  have nz : Nat.beq N 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  rw [en,eu,hn,←form,Nat.add_sub_cancel,hi,nz,ten_bad sq fresh] at run
  contradiction

private theorem ten_odd {X V N h δ p : ℕ} (choice : δ=1 ∨ δ=2) (cp : h.Coprime δ)
    (form : δ*V+N=h*X^2) (hn : N+δ=h) (dv : p^35∣V) (dn : p^8∣N)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) (sx : X<2^26) (sh : h<2^27)
    (np : 0<N) (cases : p=3 ∨ p=5) : False := by
  have co : h.Coprime (p^35) := by
    have cn : h.Coprime N := by
      rw [←hn,Nat.coprime_add_self_left] at cp
      rw [←hn,add_comm,Nat.coprime_add_self_left]
      exact cp.symm
    exact (cn.of_dvd_right ((dvd_pow_self p (by decide : 8≠0)).trans dn)).pow_right _
  have vp : 0<V := by
    by_contra! le
    rw [show V=0 by omega,zero_pow (by decide)] at sq
    exact (by positivity : 0<N^9).ne' (zero_dvd_iff.mp sq)
  obtain ⟨n,rfl⟩ := dn
  obtain ⟨C,rfl⟩ := dv
  have pos : 0<C := Nat.pos_of_mul_pos_left vp
  have small : C≤h := by
    by_contra! b
    have q : X^2≤p^35 := (Nat.pow_le_pow_left sx.le 2).trans
      ((by decide +kernel : ((2:ℕ)^26)^2≤3^35).trans (Nat.pow_le_pow_left (by omega) _))
    have t := (Nat.mul_le_mul b.le q).trans (Nat.le_mul_of_pos_left (C*p^35)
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
  have power : h∣δ^5*C+p^5*n^5 := recover_power 2 hn
    (by rw [form];exact dvd_mul_right _ _) (M:=p^35) rfl (by ring) co
  have found : h-p^5*(n*w)^5%h=C := by
    apply recover_small _ pos small
    have c := ((inv.pow 5).mul_right C).add_right (p^5*(n*w)^5)
    rw [one_pow,one_mul] at c
    apply (c.dvd_iff (dvd_refl h)).mp
    rw [show (δ*w)^5*C+p^5*(n*w)^5=(δ^5*C+p^5*n^5)*w^5 by ring]
    exact dvd_mul_of_dvd_left power _
  have run : tenOdd p δ n=true := by
    rcases cases with rfl|rfl <;> rcases choice with rfl|rfl
    · exact at_center ten_three_one (by omega) (by omega)
    · exact at_center ten_three_two (by omega) (by omega)
    · exact at_center ten_five_one (by omega) (by omega)
    · exact at_center ten_five_two (by omega) (by omega)
  subst h
  change tenClear (p^8*n) (p^35*((p^8*n+δ)-(p^5*(n*w)^5%(p^8*n+δ))))=true at run
  rw [found,ten_bad sq fresh] at run
  contradiction

theorem ten_scan {X V N h δ p : ℕ} (large : 1000<X) (choice : δ=1 ∨ δ=2)
    (cp : h.Coprime δ) (form : δ*V+N=h*X^2) (hn : N+δ=h)
    (dv : p^35∣V) (dx : p^4∣X) (sq : V^2∣N^9) (fresh : ¬V∣N^4)
    (sx : X<2^26) (sh : h<2^27) (np : 0<N)
    (cases : (p=2 ∧ X<2^24) ∨ p=3 ∨ p=5) : False := by
  have dn : p^8∣N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 8≤35)).trans dv) δ)).mpr
    rw [form,show p^8=(p^4)^2 by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  rcases cases with ⟨rfl,small⟩|odd
  · rcases choice with rfl|rfl
    · exact ten_even large (by simpa using form) hn dv dx sq fresh small sh np
    · have bad : 2∣h := by omega
      exact (by decide : (2:ℕ)≠1) (cp.symm.eq_one_of_dvd bad)
  · exact ten_odd choice cp form hn dv dn sq fresh sx sh np odd

#print axioms ten_scan

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
