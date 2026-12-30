import Three.BeneluxCenterNine

/-!
# A local obstruction for the exceptional value 25

If a prime at an endpoint grows enough to force p³ dividing both
polynomials, reducing modulo p first forces the odd prime to be 5.
A single polynomial congruence then gives the contradiction modulo 125.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Shared.TwentyFive

def P (s T : ℤ) : ℤ := 4*(s+1)+s*(s+4)*T+s^2*T^2

def Q (s T : ℤ) : ℤ := s^3-5*s^2+30*s-64+T*((s-9)*s^2-16)

private theorem congruence (a b : ℤ) :
    125 ∣ Q (5*a-1) (5*b)+100-(17+15*a+20*b)*P (5*a-1) (5*b) := by
  refine ⟨-a-4*a^2+a^3 + b*(1-4*a-35*a^2-10*a^3) +
    b^2*(-1+23*a-75*a^2-75*a^3)+b^3*(-4+40*a-100*a^2),?_⟩
  unfold P Q
  ring

theorem obstruction {p : ℕ} {s T : ℤ} (hp : p.Prime) (odd : p≠2)
    (ps : (p:ℤ) ∣ s+1) (pt : (p:ℤ) ∣ T)
    (u : (p:ℤ)^3 ∣ P s T) (w : (p:ℤ)^3 ∣ Q s T) : False := by
  have c : (p:ℤ) ∣ (100:ℤ) := by
    have z := dvd_add (dvd_mul_of_dvd_left ps (s^2-6*s+36))
      (dvd_mul_of_dvd_left pt ((s-9)*s^2-16))
    have h := dvd_sub z ((dvd_pow_self _ (by decide : 3≠0)).trans w)
    convert h using 1
    unfold Q
    ring
  have t : p ∣ 100 := by exact_mod_cast c
  have eq : p=5 := by
    have g := hp.dvd_of_dvd_pow (show p ∣ (2*5)^2 from t)
    exact Nat.prime_five.dvd_iff_eq hp.ne_one |>.mp
      ((hp.dvd_mul.mp g).resolve_left (fun h =>
        odd ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm)) |>.symm
  subst p
  obtain ⟨a,ha⟩ := ps
  obtain ⟨b,hb⟩ := pt
  rw [show s=5*a-1 by omega,hb] at u w
  norm_num only [Nat.cast_ofNat,reduceCtorEq,Int.reducePow] at u w
  have v := dvd_add (congruence a b) (dvd_mul_of_dvd_right u (17+15*a+20*b))
  have endp : (125:ℤ) ∣ 100 := by
    convert dvd_sub v w using 1
    ring
  exact (by decide : ¬(125:ℤ) ∣ 100) endp

theorem cancel {p M T : ℕ} {s : ℤ} (hp : p.Prime) (mp : 0<M) (tp : 0<T)
    (val : T.factorization p + 3 ≤ M.factorization p)
    (eq : (T:ℤ)*Q s T = 4*M*(s-9)) :
    (p:ℤ)^3 ∣ Q s T := by
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
  by_cases z : (Q s T).natAbs=0
  · rw [z];exact dvd_zero _
  have dv : (M:ℤ) ∣ (T:ℤ)*Q s T := by
    rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at dv
  have h := (Nat.factorization_le_iff_dvd mp.ne' (Nat.mul_ne_zero tp.ne' z)).mpr dv p
  rw [Nat.factorization_mul tp.ne' z,Finsupp.add_apply] at h
  exact (hp.pow_dvd_iff_le_factorization z).mpr (by omega)

end ErdosWoods.Three.Benelux.Shared.TwentyFive
