import Three.BeneluxLocatorLifts
import Three.BeneluxLocatorSound
import Three.BeneluxQuarticLow

/-!
# Excluding defect two via the lifted center test

The descent gives X < 2¹⁷ and h < 2²⁴. For 8 ∣ X the relation
R V = 2N⁴ with R odd raises the modulus to 2²⁵. Otherwise the
modulus 2¹⁷ determines N up to 128 possible lifts.
-/

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private theorem progression {N V u : ℕ} (eq : V+N=(N+1)*u)
    (dv : 2^17∣V) (du : 16∣u) :
    u*(u+1)*(u^2+1)%131072 = N%131072 := by
  have dn : 16∣N := (Nat.dvd_add_right ((show 16 ∣ (2:ℕ)^17 by decide).trans dv)).mp
    (by rw [eq];exact dvd_mul_of_dvd_right du _)
  have extra : 131072 ∣ N*u^4 :=
    (show 131072 ∣ (16:ℕ)*16^4 by decide).trans
      (Nat.mul_dvd_mul dn (pow_dvd_pow_of_dvd du 4))
  have vanish : 131072 ∣ V*((u+1)*(u^2+1)) := dvd_mul_of_dvd_left dv _
  have id : u*(u+1)*(u^2+1)+N*u^4 = N+V*((u+1)*(u^2+1)) := by
    linarith only [congrArg (fun t : ℕ => t*((u+1)*(u^2+1))) eq]
  change u*(u+1)*(u^2+1) ≡ N [MOD 131072]
  calc
    _ ≡ u*(u+1)*(u^2+1)+N*u^4 [MOD 131072] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr extra).symm.add_left (u*(u+1)*(u^2+1))
    _ = N+V*((u+1)*(u^2+1)) := id
    _ ≡ N [MOD 131072] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr vanish).add_left N

private theorem odd_case {X V N h z : ℕ} (large : 1000<X)
    (xz : X=4*z) (odd : ¬2∣z) (dv : 2^17∣V) (vd : V∣2*N^4)
    (hn : N+1=h) (form : V+N=h*X^2) (np : 0<N) (fresh : ¬V∣X^8)
    (sx : X<2^17) (sh : h<2^24) : False := by
  have pass : lifts z=true :=
    cover (i:=(z-251)/2) lifts_pass (by omega) (by omega)
  have prog : X^2*(X^2+1)*((X^2)^2+1)%131072 = N%131072 :=
    progression (by rwa [hn]) dv (by rw [xz,mul_pow];exact dvd_mul_right _ _)
  have hm (a b : ℕ) : Nat.mod a b = a%b := rfl
  simp only [lifts,Nat.pow_eq,Nat.mul_eq,Nat.succ_eq_add_one,hm,← xz,prog] at pass
  have hit : rejectLift (X^2) N=true :=
    cover (i:=N/131072) pass (Nat.mod_add_div N 131072).symm (by omega)
  have nz : Nat.beq N 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  have ne : N≠X^2 := by
    intro bad
    have f : V=X^4 := by
      rw [←hn,bad] at form
      linarith only [form]
    exact fresh (by rw [f];exact pow_dvd_pow _ (by decide))
  have neq : Nat.beq N (X^2)=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];exact ne
  have hs (a b : ℕ) : Nat.sub a b = a-b := rfl
  simp only [rejectLift,hm,hs,Nat.mul_eq,Nat.pow_eq,Nat.succ_eq_add_one] at hit
  rw [hn,←form,Nat.add_sub_cancel,Nat.mod_eq_zero_of_dvd vd,nz,neq] at hit
  contradiction

theorem two {X V N h R j : ℕ} (large : 1000<X) (jp : 2≤j) (dx : 2^j∣X)
    (dv : 2^(8*j+1)∣V) (vd : V∣2*N^4) (hn : N+1=h) (form : V+N=h*X^2)
    (np : 0<N) (fresh : ¬V∣X^8) (co : Nat.Coprime 2 R) (rd : R∣N^4)
    (c : R≡2 [MOD h]) (l : h+2≤R) (e : R*V=2*N^4) (lim : h^3 < 2^54*X) : False := by
  have sx : X<2^17 := quartic_size hn form co rd c l e lim le_rfl (by decide +kernel)
  have sh : h<2^24 := by
    by_contra! ge
    exact lim.not_ge ((Nat.mul_le_mul_left _ sx.le).trans
      ((by decide +kernel : (2:ℕ)^54*2^17≤(2^24)^3).trans (Nat.pow_le_pow_left ge _)))
  have dm : 2^17∣V := (pow_dvd_pow _ (by omega : 17≤8*j+1)).trans dv
  obtain ⟨z,xz⟩ := (show 4∣X from (pow_dvd_pow _ jp).trans dx)
  by_cases odd : 2∣z
  · have xp : 2^3∣X := by
      rw [xz];exact Nat.mul_dvd_mul (dvd_refl 4) odd
    have dn : 2^6∣N := (Nat.dvd_add_right ((pow_dvd_pow _ (by decide : 6≤17)).trans dm)).mp
      (by rw [form];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd xp 2) _)
    have vm : 2^25∣V := (co.pow_left 25).dvd_of_dvd_mul_left
      (by rw [e, show (2:ℕ)^25 = 2*(2^6)^4 by decide]; exact Nat.mul_dvd_mul (dvd_refl 2) (pow_dvd_pow_of_dvd dn 4))
    exact impossible (D:=2) (j:=3) (δ:=1) (H:=2^24) (k:=9) large (by decide)
      xp vm vd (by decide) hn (by simpa using form) np fresh (by omega)
      (by omega) (by decide) (by unfold Passed; norm_num; exact eighth_pass)
  · exact odd_case large xz odd dm vd hn form np fresh sx sh

#print axioms two

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
