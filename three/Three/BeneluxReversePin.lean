import Three.BeneluxReverseResidues

/-!
# Pinning the signed defect at the unused gcd

The lower height makes the defect at most 64, at most 20 for
adjacent columns. The unused gcd is at least 100, so its congruence
forces equality. Of six permutations, only three posit a positive
defect, and each gives small auxiliary divisors.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

def Arrangement (i j k : ℕ) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
  (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
  (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0)

theorem arrange {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : Arrangement i j k := by
  unfold Arrangement
  omega

private theorem pin {i j k g : ℕ} {C : ℤ} (o : Arrangement i j k) (hg : 100 ≤ g)
    (lo : 0 < C) (hi : C ≤ 64) (adj : j+1=i ∨ i+1=j → C ≤ 20)
    (dv : (g:ℤ) ∣ (i-k:ℤ)*(j-k:ℤ)*(C-expected i j k)) :
    3 ≤ C ∧ (((j-i:ℤ)*C + 3*(j-i:ℤ)^4).natAbs = 6 ∨ ((j-i:ℤ) = -2 ∧ C = 6)) := by
  have eq : (i-k:ℤ)*(j-k:ℤ)*(C-expected i j k) = 0 := by
    by_contra ne
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr dv)
    rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num [expected] at h adj <;> omega
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num [expected] at eq ⊢ <;> omega

theorem fixed_defect {x y i j k g a b : ℕ} (o : Arrangement i j k)
    (hi : i ≤ 2) (hj : j ≤ 2) (ij : i ≠ j)
    (large : 512 ≤ x) (high : 1000000000 ≤ y) (quad : x^2 < 2*y)
    (ea : (x+i)^3 = (y+i)*a) (eb : (x+j)^4 = (y+j)*b)
    (gx : g ∣ x+k) (gy : g ∣ y+k) (cost : 2*x ≤ g^2) :
    3*y ≤ 32*x^2 ∧
      (((j-i:ℤ)*defect x i j a b + 3*(j-i:ℤ)^4).natAbs = 6 ∨
      ((j-i:ℤ) = -2 ∧ defect x i j a b = 6)) := by
  obtain ⟨pos,hiC,adj⟩ := estimate_defect large quad hi hj ij ea eb
  have py : 0 < (y:ℤ) := by omega
  have floor : 1000000000 ≤ 32*x^2 := by
    have low := (mul_le_mul_of_nonneg_left (show 1 ≤ defect x i j a b by omega) py.le).trans hiC
    simp only [mul_one] at low
    exact high.trans (by exact_mod_cast low)
  have tall : 5000 ≤ x := by
    by_contra! small
    have := Nat.pow_le_pow_left small.le 2
    omega
  have hg : 100 ≤ g := by
    by_contra! small
    have := Nat.pow_le_pow_left (show g ≤ 99 by omega) 2
    omega
  have h₁ : defect x i j a b ≤ 64 := by
    zify at quad
    apply le_of_mul_le_mul_left _ py
    nlinarith only [quad,hiC]
  have h₂ : j+1=i ∨ i+1=j → defect x i j a b ≤ 20 := by
    intro near
    zify at quad
    apply le_of_mul_le_mul_left _ py
    nlinarith only [quad,adj near]
  obtain ⟨lo,h⟩ := pin o hg pos h₁ h₂ (at_third gx gy ea eb)
  have base := (mul_le_mul_of_nonneg_left lo py.le).trans hiC
  rw [mul_comm (y:ℤ)] at base
  exact ⟨by exact_mod_cast base,h⟩

theorem cofactor_floor {x y i j a b : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (high : 1000000000 ≤ y) (low : 3*y ≤ 32*x^2)
    (ea : (x+i)^3 = (y+i)*a) (eb : (x+j)^4 = (y+j)*b) :
    686 < a ∧ 1000000 ≤ b := by
  have tall : 9000 ≤ x := by
    by_contra! small
    have := Nat.pow_le_pow_left small.le 2
    omega
  have huge := Nat.pow_le_pow_left tall 2
  have hy : y+2 ≤ 11*x^2 := by omega
  constructor
  · by_contra! small
    have le := Nat.mul_le_mul (show y+i ≤ 11*x^2 by omega) small
    nlinarith only [ea,le,Nat.pow_le_pow_left (Nat.le_add_right x i) 3,
      Nat.mul_le_mul_left (x^2) tall,huge]
  · by_contra! small
    have le := Nat.mul_le_mul (show y+j ≤ 11*x^2 by omega) small.le
    nlinarith only [eb,le,Nat.pow_le_pow_left (Nat.le_add_right x j) 4,
      Nat.mul_le_mul_left (x^2) huge,huge]

#print axioms fixed_defect
#print axioms cofactor_floor
end ErdosWoods.Three.Benelux.Reverse
