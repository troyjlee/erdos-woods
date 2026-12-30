import Three.BeneluxFourthPair
import Three.BeneluxTwentyFive

/-!
# The odd endpoint gcd controls the center quotient

If both ninth powers suffice at the endpoints, M = U W divides
T⁸. Thus M divides gcd(M,T)⁸. When s is odd the gcd divides
2(A−25), and the separate local argument rules out equality A=25.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem common {M T V A s g : ℤ} (tp : 0<T) (par : s%2=1)
    (y : M*T+1=V^2*(T+1)) (v : 2*V=2+s*T)
    (eq : (2*(T+1)+2-s)^2=A*V) (dm : g∣M) (dt : g∣T) :
    g∣2*(A-25) := by
  have p : 4*M=4*(s+1)+T*(s*(s+4)+s^2*T) := by
    apply mul_right_cancel₀ tp.ne'
    have c : (T+1)*(2+s*T)^2=4*(M*T+1) := by rw [←v,y];ring
    linarith only [c]
  have u : g∣4*(s+1) := (dvd_add_left
    (dvd_mul_of_dvd_left dt (s*(s+4)+s^2*T))).mp
      (p ▸ dvd_mul_of_dvd_right dm 4)
  obtain ⟨k,hk⟩ : (2:ℤ)∣s-9 := by omega
  have id : 2*(A-25)=4*(s+1)*k+T*(32-8*s-A*s+8*T) := by
    linarith only [eq,congrArg (fun t : ℤ => t*A) v,congrArg (fun t : ℤ => t*(s+1)) hk]
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_left u k) (dvd_mul_of_dvd_left dt _)

theorem endpoint_cap {M T V : ℕ} {A s : ℤ} (tp : 0<T) (par : s%2=1)
    (y : M*T+1=V^2*(T+1)) (v : 2*(V:ℤ)=2+s*T)
    (eq : (2*((T:ℤ)+1)+2-s)^2=A*V) (ne : A≠25) (dvd : M∣T^8) :
    (V:ℤ)≤(2*(A-25))^4 := by
  let g := M.gcd T
  have d : (g:ℤ)∣2*(A-25) := common (M:=(M:ℤ)) (by exact_mod_cast tp) par (by exact_mod_cast y)
    v eq (by exact_mod_cast (Nat.gcd_dvd_left M T)) (by exact_mod_cast (Nat.gcd_dvd_right M T))
  have vg : V^2≤M := by
    apply Nat.le_of_mul_le_mul_right _ tp
    by_cases z : V=0
    · simp [z]
    linarith only [y,Nat.pow_le_pow_left (show 1≤V by omega) 2]
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ tp
  have upper : M≤g^8 := Nat.le_of_dvd (by positivity) (gcd_power (by decide) dvd)
  have bas : V≤g^4 := by
    by_contra! high
    have c := Nat.pow_lt_pow_left high (by decide : 2≠0)
    rw [←pow_mul,show 4*2=8 by decide] at c
    omega
  have ga : (g:ℤ)≤ |2*(A-25)| := by
    rw [←Int.natCast_natAbs]
    apply Int.ofNat_le.mpr
    exact Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp d)
  exact (show (V:ℤ)≤(g:ℤ)^4 by exact_mod_cast bas).trans
    (by simpa only [Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] using
      pow_le_pow_left₀ (by omega : (0:ℤ)≤g) ga 4)

#print axioms endpoint_cap
end ErdosWoods.Three.Benelux.Dividing.Nine
