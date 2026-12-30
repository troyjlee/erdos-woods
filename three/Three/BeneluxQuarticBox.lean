import Three.BeneluxQuarticStep

/-!
# A short interval for the normalized fourth-power quotient at defect two

The bounds h ≤ 8a² and a X² ≤ 4h² give X⁴ ≤ 128h³.
Since h³ < 2⁹⁵ X, we get X < 2³⁴ and h < 2⁴³.
The opposite inequality 2⁷²a ≤ h³ forces h > 2²⁷.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem height_limit {h X a : ℕ} (hp : 0<h)
    (lim : h^3 < 2^95*X) (q : h≤8*a^2) (u : a*X^2 ≤ 4*h^2) :
    X<2^34 ∧ h<2^43 := by
  have upper : X^4≤128*h^3 := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ X^4*(8*a^2) := Nat.mul_le_mul_left _ q
      _ = 8*(a*X^2)^2 := by ring
      _ ≤ 8*(4*h^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
      _ = _ := by ring
  have cut : X<2^34 := by
    by_contra! ge
    have bad := upper.trans_lt (Nat.mul_lt_mul_of_pos_left lim (by decide))
    apply bad.not_ge
    rw [←mul_assoc,show 128*2^95=(2^34)^3 by decide +kernel,pow_succ X 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ge _)
  refine ⟨cut,?_⟩
  by_contra! ge
  exact lim.not_ge ((Nat.mul_le_mul_left _ cut.le).trans
    ((by decide +kernel : (2:ℕ)^95*2^34≤(2^43)^3).trans (Nat.pow_le_pow_left ge _)))

theorem quartic_box {N R X V h : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (hi : 2^72<N^3)
    (big : 2^73≤V) (lim : h^3 < 2^95*X) :
    2^27≤N ∧ h<2^43 ∧ X<2^34 := by
  have np : 2^24<N := by
    by_contra! bad
    exact hi.not_ge ((Nat.pow_le_pow_left bad 3).trans (by decide))
  have hp : 0<h := by omega
  obtain ⟨a,_,r,q⟩ := quartic_step (by omega) hn co dv c l
  have av : h*(a*V)≤2*h^4 := by
    calc
      _ = (h*a)*V := by ring
      _ ≤ R*V := Nat.mul_le_mul_right _ (by omega)
      _ = 2*N^4 := e
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have bound : a*V≤2*h^3 :=
    le_of_mul_le_mul_left (av.trans_eq (by ring : 2*h^4=h*(2*h^3))) hp
  have low : 2^72*a≤h^3 := by
    apply le_of_mul_le_mul_left _ (by decide : 0<(2:ℕ))
    exact le_trans (by ring : 2*(2^72*a)=a*2^73).le
      ((Nat.mul_le_mul_left _ big).trans bound)
  have mid : 2^27≤N := by
    have b : (2^72)^2≤8*h^5 := by
      apply le_of_mul_le_mul_right _ hp
      calc
        _ ≤ (2^72)^2*(8*a^2) := Nat.mul_le_mul_left _ q
        _ = 8*(2^72*a)^2 := by ring
        _ ≤ 8*(h^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
        _ = _ := by ring
    by_contra! bad
    exact (by decide +kernel : ¬ ((2:ℕ)^72)^2≤8*(2^27)^5)
      (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have u : a*X^2≤4*h^2 := by
    have ne : N≤V := by
      by_contra! bad
      have b : 2≤X^2 := by
        by_contra! sm
        have := Nat.mul_le_mul_left h (show X^2≤1 by omega)
        omega
      have z := Nat.mul_le_mul_left h b
      omega
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = a*(V+N) := by rw [form];ring
      _ ≤ a*(V+V) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(a*V) := by ring
      _ ≤ 2*(2*h^3) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  exact ⟨mid,(height_limit hp lim q u).symm⟩

#print axioms quartic_box
end ErdosWoods.Three.Benelux.Dividing.Tenth
