import Three.BeneluxLocatorBounds
import Three.BeneluxLocatorPairs
import Three.BeneluxLocatorSound

/-! # The denominator of N⁴/V and the center search for D ≥ 3 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {X V N h δ D R s : ℕ}

theorem powers (vp : 0<V) (np : 0<N) (hn : N+δ=h) (form : δ*V+N=h*X^2)
    (cp : h.Coprime δ) (cap : V^2∣X^17) (e : R*V=D*N^4)
    (co : D.Coprime R) (nr : N<R) :
    D^4∣N ∧ D^17∣V ∧ D^16<N^3 ∧ D^2∣X := by
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^4∣N^17 := by
    have f : V^4∣(X^2)^17 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 4=2*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 4≤17)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 17)
  have dn : D^4∣N := by
    apply (co.pow 4 4).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^16)
    rw [show D^4*N^16=(D*N^4)^4 by ring,←e,mul_pow,
      mul_assoc (R^4),←pow_succ' N 16]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have dv : D^17 ∣ V := by
    apply (co.pow_left 17).dvd_of_dvd_mul_left
    rw [e,show D^17=D*(D^4)^4 by ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dn _)
  have small : D^16 < N^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N*D))
    calc
      _ = N*D^17 := by ring
      _ < R*V := Nat.mul_lt_mul_of_lt_of_le nr (Nat.le_of_dvd vp dv) (by positivity)
      _ = _ := by rw [e];ring
  refine ⟨dn,dv,small,?_⟩
  have cn : h.Coprime N := by
    rw [←hn,Nat.coprime_add_self_left] at cp
    rw [←hn,add_comm,Nat.coprime_add_self_left]
    exact cp.symm
  apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
  rw [←pow_mul]
  apply (cn.symm.of_dvd_left dn).dvd_of_dvd_mul_left
  rw [←form]
  exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 4≤17)).trans dv) _) dn

theorem greater (large : 1000<X) (choice : δ=1 ∨ δ=2) (hn : N+δ=h) (hs : h≤s)
    (form : δ*V+N=h*X^2) (co : D.Coprime R) (cp : h.Coprime δ)
    (dv : R∣N^4) (c : R≡δ^4*D [MOD h]) (l : h+δ^4*D≤R) (e : R*V=D*N^4)
    (d : 3≤D) (dn : D^4∣N) (big : D^16<N^3) (upper : s^3<2^105)
    (improve : X^96≤2^160*s^89 → X<2^26 ∧ s^3<2^53*X)
    (dx : D^2∣X) (vp : D^17∣V) (np : 0<N) (fresh : ¬V∣X^8) : False := by
  obtain ⟨dd,nh,size⟩ := bounds large choice hn hs form co cp dv c l e d dn big upper improve
  have ok := checked d dd
  unfold both rangeTest at ok
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  have small : X≤D^2*2^(depth D+5) := by
    by_contra! bad
    exact (size.trans_le ok.1.1.1).not_ge (Nat.pow_le_pow_left bad.le _)
  have pass : Passed 2 D δ 100000000 (depth D) := by
    rcases choice with rfl|rfl;exact ok.1.2;exact ok.2
  exact impossible large (by decide : 0<2) dx vp (Dvd.intro_left R e)
    (by omega) hn form np fresh small nh ok.1.1.2 pass

#print axioms greater
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
