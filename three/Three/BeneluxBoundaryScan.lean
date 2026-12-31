import Three.BeneluxBoundaryCenters
import Three.BeneluxLocatorSound

/-!
# The small-prime boundary at the center

Since p³ divides X, the power p²⁶ divides X¹⁰. Thus the finite
congruence expansion locates N exactly for either normalized shift.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private theorem done_row {M δ u t N V : ℕ} (np : 0<N) (low : N<2^24)
    (dp : 0<δ) (found : δ*t%M=N) (form : δ*V+N=(N+δ)*u)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) : boundaryRow M δ u t=false := by
  let n := δ*t%M
  let v := ((n+δ)*u-n)/δ
  have vn : v=V := by
    unfold v n
    rw [found,←form,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ dp]
  have hi : Nat.ble 16777216 N=false := by rw [Bool.eq_false_iff,Ne,Nat.ble_eq];omega
  have nz : Nat.beq N 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  have no : Nat.beq (N^4%V) 0=false := by
    rw [Bool.eq_false_iff,Ne,Nat.beq_eq]
    exact fun z => fresh (Nat.dvd_of_mod_eq_zero z)
  change (bif Nat.ble 16777216 n then true else
    Nat.beq n 0 || !Nat.beq (n^9%v^2) 0 || Nat.beq (n^4%v) 0)=false
  rw [vn,show n=N from found,hi,nz,Nat.mod_eq_zero_of_dvd sq,no]
  rfl

private theorem check_all {X p z δ : ℕ} (large : 1000<X) (choice : δ=1 ∨ δ=2)
    (xz : X=p^3*z) (sx : X<2^22) (cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7) :
    boundaryRow (p^26) δ (X^2) (X^2*(X^2+1)*((X^2)^2+1))=true := by
  have ok : boundaryBoth p z=true := by
    rcases cases with rfl|rfl|rfl|rfl
    · exact at_center boundary2 (by omega) (by omega)
    · exact at_center boundary3 (by omega) (by omega)
    · exact at_center boundary5 (by omega) (by omega)
    · exact at_center boundary7 (by omega) (by omega)
  simp only [boundaryBoth,Bool.and_eq_true] at ok
  rw [xz]
  rcases choice with rfl|rfl
  · exact ok.1
  · exact ok.2

theorem boundary_scan {X V N h δ p : ℕ} (large : 1000<X) (choice : δ=1 ∨ δ=2)
    (form : δ*V+N=h*X^2) (hn : N+δ=h) (dv : p^26∣V) (dx : p^3∣X)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) (sx : X<2^22) (sh : h<2^24)
    (np : 0<N) (cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7) : False := by
  have gone : p^26∣(X^2)^5 := by
    rw [←pow_mul]
    exact (pow_dvd_pow p (show 26≤3*(2*5) by decide)).trans
      (by rw [pow_mul];exact pow_dvd_pow_of_dvd dx _)
  have c : N≡(N+δ)*X^2 [MOD p^26] := by
    rw [hn,←form]
    simpa only [zero_add] using ((Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right dv δ)).add_right N).symm
  have low : N<2^24 := by omega
  have sm : N<p^26 := low.trans_le
    ((by decide : 2^24≤(2:ℕ)^26).trans (Nat.pow_le_pow_left (by omega) _))
  have found : δ*(X^2*(X^2+1)*((X^2)^2+1))%p^26=N := by
    rw [←mul_assoc,←mul_assoc]
    exact locate c gone sm
  obtain ⟨z,xz⟩ := dx
  have pass := check_all large choice xz sx cases
  rw [done_row np low (by omega) found (by rwa [hn]) sq fresh] at pass
  contradiction

#print axioms boundary_scan

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
