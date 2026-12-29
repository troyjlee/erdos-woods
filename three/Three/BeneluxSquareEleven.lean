import Three.BeneluxSquareCosts

/-!
# Exponent 11/9 for mixed square and cube divisibility

Apply the rational polynomial tests with z=X/Y and s=e/k for e=±1,
where the sign records the orientation of the two columns. The hypothesis
on the ratio cuts off just the range where the two tests are applied.
The final pair of corollaries uses a single large-entry threshold.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.SquareStep

private theorem signed {x y k M E Z : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hx : 0 < x) (large : 1000000*x ≤ y)
    (sq : x^2 = y*k) (hE : y*E = M^2) (hZ : y*Z = M*x)
    (rel : (y+(e:ℚ))*M = 3*k*y-k*x+e*(3*x-y)) :
    y^9 < 800*x^11 := by
  have hy : 0 < y := by omega
  have hk : 0 < k := Nat.pos_of_dvd_of_pos
    (show k ∣ x^2 by rw [sq]; exact dvd_mul_left _ _) (Nat.pow_pos hx)
  have px : (0:ℚ) < x := by exact_mod_cast hx
  have py : (0:ℚ) < y := by exact_mod_cast hy
  have pk : (0:ℚ) < k := by exact_mod_cast hk
  have pk' : (1:ℚ) ≤ k := by exact_mod_cast hk
  have psq : (x:ℚ)^2 = y*k := by exact_mod_cast sq
  have e2 : (e:ℚ)^2 = 1 := by rcases he with rfl|rfl <;> norm_num
  let z := (x:ℚ)/y
  let s := (e:ℚ)/k
  have hz : 0 < z := div_pos px py
  have tiny : z ≤ 1/1000000 := by
    unfold z
    rw [div_le_div_iff₀ py (by norm_num : (0:ℚ)<1000000), one_mul,mul_comm]
    exact_mod_cast large
  have hs : |s| ≤ 1 := by
    have h : |(e:ℚ)| = 1 := by rcases he with rfl|rfl <;> norm_num
    unfold s
    rw [abs_div, h, abs_of_pos pk]
    exact (div_le_one pk).mpr pk'
  have h₁ : s*((e*k:ℤ):ℚ) = 1 := by
    unfold s
    push_cast
    field_simp
    nlinarith only [e2]
  have hv : s*z^2 = (e:ℚ)/y := by
    unfold s z
    rw [div_pow,psq]
    field_simp
  have h₂ : s*V z s*((e*M:ℤ):ℚ) = U z s := by
    unfold V U
    rw [hv]
    unfold s z
    push_cast
    field_simp
    nlinarith only [rel, congrArg (fun t : ℚ => t*(y+(e:ℚ))*M) e2]
  have h₃ : ((e*Z:ℤ):ℚ) = z*((e*M:ℤ):ℚ) := by
    unfold z
    push_cast
    field_simp
    have hz' : (y:ℚ)*Z = M*x := by exact_mod_cast hZ
    nlinarith only [hz', congrArg (fun t : ℚ => t*e) hz']
  have h₄ : ((e*E:ℤ):ℚ) = s*z^2*((e*M:ℤ):ℚ)^2 := by
    rw [hv]
    push_cast
    rw [mul_pow,e2]
    field_simp
    have hx' : (y:ℚ)*E = M^2 := by exact_mod_cast hE
    nlinarith only [hx', congrArg (fun t : ℚ => t*e) hx']
  have test := forced hz tiny hs h₁ h₂ h₃ h₄
  have value : z*(z^3/s)^2 = (x:ℚ)^11/y^9 := by
    rw [div_pow, show s^2 = 1/(k:ℚ)^2 by unfold s; rw [div_pow,e2]]
    unfold z
    have q : (k:ℚ) = x^2/(y:ℚ) := by rw [psq]; field_simp
    rw [q]
    field_simp
  rw [value,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm] at test
  exact_mod_cast test

theorem eleven {x y M k : ℕ} (hx : 0 < x) (large : 1000000*x ≤ y)
    (sq : x^2 = y*k) (div : Nat.gcd x y ∣ M)
    (rel : (y+1)*M+y+k*x = 3*(k*y+x) ∨ y*M+(k+3)*x = (3*k+1)*y+M) :
    y^9 < 800*x^11 := by
  have pay : y ∣ (Nat.gcd x y)^2 := by
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  obtain ⟨E,hE⟩ := pay.trans (pow_dvd_pow_of_dvd div 2)
  obtain ⟨Z,hZ⟩ := pay.trans (by rw [pow_two]; exact Nat.mul_dvd_mul div (Nat.gcd_dvd_left x y)
    : (Nat.gcd x y)^2 ∣ M*x)
  rcases rel with h|h
  · apply signed (e:=1) (.inl rfl) hx large sq hE.symm hZ.symm
    norm_num
    have t : ((y:ℚ)+1)*M+y+k*x = 3*(k*y+x) := by exact_mod_cast h
    nlinarith only [t]
  · apply signed (e:=-1) (.inr rfl) hx large sq hE.symm hZ.symm
    norm_num
    have t : (y:ℚ)*M+(k+3)*x = (3*k+1)*y+M := by exact_mod_cast h
    nlinarith only [t]

theorem first_ratio {a b : ℕ} (ha : 0 < a) (large : 1000000*a ≤ b)
    (left : b ∣ a^2) (right : b+1 ∣ (a+1)^3) : b^9 < 800*a^11 := by
  obtain ⟨_,_,sq,div,rel⟩ := first_parameters ha (by omega) left right
  exact eleven ha large sq div (.inl rel)

theorem second_ratio {a b : ℕ} (large : 1000000*(a+1) ≤ b+1)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^2) : (b+1)^9 < 800*(a+1)^11 := by
  obtain ⟨_,_,sq,div,rel⟩ := second_parameters (by omega) left right
  exact eleven (by omega) large sq div (.inr rel)

private theorem threshold {x y : ℕ} (big : 4*10^31 ≤ y)
    (h : 1000000*x ≤ y → y^9 < 800*x^11) : y^9 < 800*x^11 := by
  by_cases wide : 1000000*x ≤ y
  · exact h wide
  have factor : 1000000^11 ≤ 800*y^2 :=
    le_trans (by decide) (Nat.mul_le_mul_left 800 (Nat.pow_le_pow_left big 2))
  apply Nat.lt_of_mul_lt_mul_left (a:=y^2)
  calc
    y^2*y^9 = y^11 := by ring
    _ < (1000000*x)^11 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 1000000^11*x^11 := mul_pow _ _ _
    _ ≤ 800*y^2*x^11 := Nat.mul_le_mul_right _ factor
    _ = y^2*(800*x^11) := by ring

theorem first_eleven {a b : ℕ} (ha : 0 < a) (large : 4*10^31 ≤ b)
    (left : b ∣ a^2) (right : b+1 ∣ (a+1)^3) : b^9 < 800*a^11 :=
  threshold large (fun h => first_ratio ha h left right)

theorem second_eleven {a b : ℕ} (large : 4*10^31 ≤ b+1)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^2) : (b+1)^9 < 800*(a+1)^11 :=
  threshold large (fun h => second_ratio h left right)

#print axioms first_eleven
#print axioms second_eleven

end ErdosWoods.Three.Benelux.SquareStep
