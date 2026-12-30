import Three.BeneluxTenthNormalized

/-!
# A second descent for the normalized fourth-power quotient

For defect two, write R = ha+2 with N=h−1 and R dividing N⁴.
Modulo R, aN is congruent to −(a+2), so R also divides (a+2)⁴.
The complementary integer A satisfies a ∣ 2A−16. The exceptional
value 8 would give an odd R with 8R a fourth power. This yields
the quadratic estimate h ≤ 8a².
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem four_ne {R a : ℕ} (co : Nat.Coprime 2 R) (e : (a+2)^4=R*8) : False := by
  have dv := Nat.prime_two.dvd_of_dvd_pow (show 2∣(a+2)^4 by
    rw [e];exact dvd_mul_of_dvd_right (by decide) _)
  have d : 2*8 ∣ R*8 := by
    rw [←e,show 2*8=2^4 by decide]
    exact pow_dvd_pow_of_dvd dv 4
  exact (by decide : 2≠1) (co.eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_right (by decide) d))

private theorem second {R h a : ℕ} (hi : 2^24≤h) (ap : 0<a) (e : R=2+h*a)
    (co : Nat.Coprime 2 R) (rd : R∣(a+2)^4) : h≤8*a^2 := by
  have bound := Nat.le_of_dvd (show 0<(a+2)^4 by positivity) rd
  have large : 16≤a := by
    by_contra! lo
    have b := bound.trans (Nat.pow_le_pow_left (show a+2≤17 by omega) 4)
    have u := Nat.le_mul_of_pos_right h ap
    omega
  obtain ⟨A,w⟩ := rd
  have ne : A≠8 := by rintro rfl;exact four_ne co w
  have z : 16 ≡ 2*A [MOD a] := by
    calc
      16 = 2^4 := by decide
      _ ≡ (a+2)^4 [MOD a] := (show 2≡a+2 [MOD a] by simp [Nat.ModEq]).pow _
      _ = R*A := w
      _ ≡ 2*A [MOD a] := (show R≡2 [MOD a] by rw [e];simp [Nat.ModEq]).mul_right _
  have le : a≤2*A := by
    rcases lt_or_gt_of_ne ne with l|l
    · have q := Nat.le_of_dvd (show 0<16-2*A by omega)
        ((Nat.modEq_iff_dvd' (by omega)).mp z.symm)
      have u : 0<A := Nat.pos_of_mul_pos_left (w ▸ (by positivity : 0<(a+2)^4))
      omega
    have q := Nat.le_of_dvd (show 0<2*A-16 by omega)
      ((Nat.modEq_iff_dvd' (by omega)).mp z)
    omega
  have cmp : (a+2)^4≤4*a^4 := by
    apply le_of_mul_le_mul_left _ (by decide : 0<(4:ℕ)^4)
    calc
      _ = (4*(a+2))^4 := by ring
      _ ≤ (5*a)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 5^4*a^4 := by ring
      _ ≤ (4^4*4)*a^4 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by positivity : 0<a^2)
  calc
    _ = (h*a)*a := by ring
    _ ≤ R*(2*A) := Nat.mul_le_mul (by omega) le
    _ = 2*(a+2)^4 := by rw [w];ring
    _ ≤ 2*(4*a^4) := Nat.mul_le_mul_left _ cmp
    _ = _ := by ring

theorem quartic_step {N R h : ℕ} (hi : 2^24≤h) (hn : N+1=h) (co : Nat.Coprime 2 R)
    (dv : R∣N^4) (c : R≡2 [MOD h]) (l : h+2≤R) :
    ∃ a : ℕ, 0<a ∧ R=2+h*a ∧ h≤8*a^2 := by
  obtain ⟨a,e⟩ := (Nat.modEq_iff_dvd' (by omega)).mp c.symm
  have ap : 0<a := by by_contra! q;rw [show a=0 by omega,mul_zero] at e;omega
  have d : R=2+h*a := by omega
  refine ⟨a,ap,d,second hi ap d co ?_⟩
  have g : N.gcd R∣a+2 := by
    have w := Nat.dvd_sub (Nat.gcd_dvd_right N R) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left N R) a)
    rwa [show R-N*a=a+2 by rw [d,←hn,add_mul,one_mul];omega] at w
  apply dvd_trans _ (pow_dvd_pow_of_dvd g 4)
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd dv (dvd_pow_self _ (by decide))

#print axioms quartic_step
end ErdosWoods.Three.Benelux.Dividing.Tenth
