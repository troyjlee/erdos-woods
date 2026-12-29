import Three.BeneluxSquareCosts
import Three.BeneluxTightSharp

/-!
# The two-step comparison at an odd larger start

Both endpoint denominators are odd. The scaled integer from
`Tight.relation` is therefore divisible by four, and its quotient
retains the gcd factor. All four arguments of the polynomial test
then lie on the half-integer lattice.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Tight
open SquareStep

private theorem signed_odd {x y k M E Z : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hx : 0 < x) (large : 2^24*x ≤ y) (wide : 2 ≤ k)
    (sq : x^2 = y*k) (hE : M^2 = y*E) (hZ : M*x = y*Z)
    (rel : (y+2*(e:ℚ))*M = 3*k*y-k*x+2*e*(3*x-y)) :
    y^9 < 4096*x^11 := by
  have hy : 0 < y := by omega
  have px : (0:ℚ) < x := by exact_mod_cast hx
  have py : (0:ℚ) < y := by exact_mod_cast hy
  have pk' : (2:ℚ) ≤ k := by exact_mod_cast wide
  have pk : (0:ℚ) < k := by linarith only [pk']
  have psq : (x:ℚ)^2 = y*k := by exact_mod_cast sq
  have e2 : (e:ℚ)^2 = 1 := by rcases he with rfl|rfl <;> norm_num
  let z := (x:ℚ)/y
  let s := 2*(e:ℚ)/k
  have hz : 0 < z := div_pos px py
  have tiny : z ≤ 1/2^24 := by
    unfold z
    rw [div_le_div_iff₀ py (by norm_num : (0:ℚ)<2^24), one_mul,mul_comm]
    exact_mod_cast large
  have hs : |s| ≤ 1 := by
    have h : |(e:ℚ)| = 1 := by rcases he with rfl|rfl <;> norm_num
    unfold s
    rw [abs_div,abs_mul,h,abs_of_pos pk]
    norm_num
    exact (div_le_one pk).mpr pk'
  have h₁ : s*(((e*k:ℤ):ℚ)/2) = 1 := by
    unfold s
    push_cast
    field_simp
    nlinarith only [e2]
  have hv : s*z^2 = 2*(e:ℚ)/y := by
    unfold s z
    rw [div_pow,psq]
    field_simp
  have h₂ : s*V z s*(((e*M:ℤ):ℚ)/2) = U z s := by
    unfold V U
    rw [hv]
    unfold s z
    push_cast
    field_simp
    nlinarith only [rel,congrArg (fun t : ℚ => t*(y+2*(e:ℚ))*M) e2]
  have h₃ : ((e*Z:ℤ):ℚ)/2 = z*(((e*M:ℤ):ℚ)/2) := by
    unfold z
    push_cast
    field_simp
    have hz' : (M:ℚ)*x = y*Z := by exact_mod_cast hZ
    nlinarith only [hz', congrArg (fun t : ℚ => t*e) hz']
  have h₄ : ((e*E:ℤ):ℚ)/2 = s*z^2*(((e*M:ℤ):ℚ)/2)^2 := by
    rw [hv]
    push_cast
    rw [div_pow,mul_pow,e2]
    field_simp
    have hx' : (M:ℚ)^2 = y*E := by exact_mod_cast hE
    nlinarith only [hx',congrArg (fun t : ℚ => t*e) hx']
  have test := forced2 (k:=e*k) (M:=e*M) (Z:=e*Z) (E:=e*E) hz tiny hs h₁ h₂ h₃ h₄
  have value : z*(z^3/s)^2 = (x:ℚ)^11/(4*y^9) := by
    have v : s^2 = 4/(k:ℚ)^2 := by unfold s; rw [div_pow,mul_pow,e2]; norm_num
    rw [div_pow,v]
    unfold z
    have q : (k:ℚ) = x^2/(y:ℚ) := by rw [psq]; field_simp
    rw [q]
    field_simp
  rw [value,div_lt_div_iff₀ (by norm_num) (by positivity)] at test
  have result : (y:ℚ)^9 < 4096*x^11 := by linarith only [test]
  exact_mod_cast result

private theorem cop_four {u : ℕ} (odd : ¬2 ∣ u) : Nat.Coprime 4 u :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 2

private theorem odd_ratio {x y a b k : ℕ} (hx : 0 < x) (large : 2^24*x ≤ y)
    (odd : ¬2 ∣ y) (hk : 1000 ≤ k) (sq : x^2=y*k) (cube : b ∣ a^3)
    (sep : x+2=a ∧ y+2=b ∨ a+2=x ∧ b+2=y) : y^9 < 4096*x^11 := by
  obtain ⟨M,g,rel⟩ := relation (by omega) (by decide) (by decide) hk sq cube sep
  have div : 4 ∣ M := by
    rcases rel with pos|neg
    · apply (cop_four (show ¬ 2 ∣ y+2 by omega)).dvd_of_dvd_mul_left
      have h : (y+2)*M + 4*(2*y+k*x) = 4*(3*(k*y+2*x)) := by linarith only [pos]
      exact (Nat.dvd_add_iff_left (dvd_mul_right 4 _)).mpr (h.symm ▸ dvd_mul_right _ _)
    · apply (cop_four (show ¬ 2 ∣ y-2 by omega)).dvd_of_dvd_mul_left
      have e : (y-2)*M + 2*M = y*M := by rw [←add_mul, Nat.sub_add_cancel (by omega)]
      have h : (y-2)*M + 4*((k+3*2)*x) = 4*((3*k+2)*y) := by linarith only [e,neg]
      exact (Nat.dvd_add_iff_left (dvd_mul_right 4 _)).mpr (h.symm ▸ dvd_mul_right _ _)
  obtain ⟨N,rfl⟩ := div
  have gn : Nat.gcd x y ∣ N :=
    (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x y) (cop_four odd).symm).dvd_of_dvd_mul_left g
  have pay : y ∣ (Nat.gcd x y)^2 := by
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  obtain ⟨E,hE⟩ := pay.trans (pow_dvd_pow_of_dvd gn 2)
  obtain ⟨Z,hZ⟩ := pay.trans (by rw [pow_two]; exact Nat.mul_dvd_mul gn (Nat.gcd_dvd_left x y)
    : (Nat.gcd x y)^2 ∣ N*x)
  rcases rel with pos|neg
  · apply signed_odd (e:=1) (.inl rfl) hx large (by omega) sq hE hZ
    have h : ((y:ℚ)+2)*(4*N)+4*2*y+4*k*x = 12*(k*y+2*x) := by exact_mod_cast pos
    norm_num
    linarith only [h]
  · apply signed_odd (e:=-1) (.inr rfl) hx large (by omega) sq hE hZ
    have h : (y:ℚ)*(4*N)+4*(k+3*2)*x = 4*(3*k+2)*y+2*(4*N) := by exact_mod_cast neg
    norm_num
    linarith only [h]

/-- At odd starts the far comparison applies from the lower threshold 2^129. -/
theorem far_odd {x y i j : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^129 ≤ y) (odd : ¬ 2 ∣ y)
    (hi : i < 3) (hj : j < 3) (sep : i+2=j ∨ j+2=i)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) : y^9 ≤ 2^13*x^11 := by
  have large : 400 ≤ x := by
    by_contra! small
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have u := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 401) 2)
    omega
  have bound : (y+i)^9 ≤ 4096*(x+i)^11 := by
    by_cases wide : 2^24*(x+i) ≤ y+i
    · have upper := square_cube hx lt (by omega) hi hj (by omega) sq cube
      obtain ⟨k,hk⟩ := sq
      have big : 1000 ≤ k := by
        have h : y^3 ≤ 2^12*((y+i)^2*k^2) := by
          apply upper.trans
          rw [←mul_pow,←hk,←pow_mul]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
        have small : y ≤ 2^14*k^2 := by
          apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < y^2)
          calc
            _ = y^3 := by ring
            _ ≤ _ := h
            _ ≤ 2^12*((2*y)^2*k^2) := Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
            _ = _ := by ring
        by_contra! little
        have := small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left little.le 2))
        omega
      exact (odd_ratio (by omega) wide (by omega) big hk cube (by omega)).le
    · have h : (2^24)^11 ≤ 4096*(y+i)^2 := le_trans (by decide : (2^24)^11 ≤ 4096*((2:ℕ)^129)^2)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (y+i)^2)
      calc
        _ = (y+i)^11 := by ring
        _ ≤ (2^24*(x+i))^11 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 4096*(y+i)^2*(x+i)^11 := by rw [mul_pow];exact Nat.mul_le_mul_right _ h
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 200^11)
  calc
    _ ≤ 200^11*(4096*(x+i)^11) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) _).trans bound)
    _ = 4096*(200*(x+i))^11 := by rw [mul_pow,mul_left_comm]
    _ ≤ 4096*(201*x)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4096*201^11)*x^11 := by rw [mul_pow,mul_assoc]
    _ ≤ (200^11*2^13)*x^11 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := mul_assoc _ _ _

#print axioms far_odd

end ErdosWoods.Three.Benelux.Tight
