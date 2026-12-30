import Three.BeneluxQuarticStep

/-! # Defect two is incompatible with the available height at denominator fourteen -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem size {X h a : ℕ} (hp : 0<h) (lim : h^3 < 2^95*X) (q : h≤32*a^2)
    (u : a*X^2 ≤ 2*h^2) (v : 2^112*a≤h^3) : False := by
  have small : h<2^43 := by
    have z : h^9 < 32*4*(2^95)^4 := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (h^4))
      calc
        _ = h*(h^3)^4 := by ring
        _ < h*(2^95*X)^4 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lim (by decide)) hp
        _ ≤ 32*a^2*(2^95*X)^4 := Nat.mul_le_mul_right _ q
        _ = (32*(2^95)^4)*(a*X^2)^2 := by ring
        _ ≤ (32*(2^95)^4)*(2*h^2)^2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
        _ = _ := by ring
    by_contra! ge
    exact z.not_ge ((by decide +kernel : 32*4*((2:ℕ)^95)^4 ≤ (2^43)^9).trans
      (Nat.pow_le_pow_left ge _))
  have bad : (2^112)^2≤32*h^5 := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ (2^112)^2*(32*a^2) := Nat.mul_le_mul_left _ q
      _ = 32*(2^112*a)^2 := by ring
      _ ≤ 32*(h^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
      _ = _ := by ring
  exact (by decide +kernel : ¬ ((2:ℕ)^112)^2≤32*(2^43)^5)
    (bad.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le _)))

theorem quartic_bound {N R X V h : ℕ} (hn : N+1=h)
    (form : V+N=h*X^2) (xp : N≤X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (hi : 2^28≤N)
    (big : 2^113≤V) (lim : h^3 < 2^95*X) : False := by
  obtain ⟨a,ap,r,q⟩ := quartic_step (by omega) hn co dv c l
  have np : 0<N := by omega
  have z : N*X^2 ≤ V := by rw [←hn,add_mul,one_mul] at form;omega
  have u : a*X^2 ≤ 2*h^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<N^2)
    calc
      _ = (N*a)*(N*X^2) := by ring
      _ ≤ R*V := Nat.mul_le_mul ((Nat.mul_le_mul_right a (by omega : N≤h)).trans
        (by omega)) z
      _ = 2*N^2*N^2 := by rw [e];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  apply size (by omega) lim (by omega) u
  apply le_of_mul_le_mul_right _ (by omega : 0<2*h)
  calc
    _ = (h*a)*2^113 := by ring
    _ ≤ R*V := Nat.mul_le_mul (by omega) big
    _ = 2*N^4 := e
    _ ≤ 2*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

#print axioms quartic_bound
end ErdosWoods.Three.Benelux.Dividing.Tenth
