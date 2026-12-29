import Three.BeneluxThirteen

/-!
# Three consecutive entries cannot all divide the corresponding cubes

Each larger entry then divides the cube of the gap. For even y, halve
the endpoint that is 2 modulo 4. The three resulting divisors are
pairwise coprime and their product exceeds half the cube of the gap.
They would all have to be cubes, including two consecutive integers.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace TripleCube

private theorem divides {a b : ℕ} (lt : a < b) (cap : b ∣ a^3) :
    b ∣ (b-a)^3 := by
  have h : b ∣ b^3 + 3*b*a^2 := dvd_add (dvd_pow_self _ (by decide))
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have e : (b-a)^3 + 3*b^2*a + a^3 = b^3 + 3*b*a^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  rw [←e] at h
  exact (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 3) a)).mpr
      ((Nat.dvd_add_iff_left cap).mpr h)

private theorem product {p r d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (a : p ∣ d^3) (b : p+1 ∣ d^3) (c : r ∣ d^3)
    (x : p.Coprime r) (y : (p+1).Coprime r)
    (big : d^3 < 2*(p*(p+1)*r)) : False := by
  have cp : p.Coprime (p+1) := by simp
  have dv := (x.symm.mul_right y.symm).symm
  obtain ⟨k,e⟩ := dv.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd a b) c
  have hk : k = 1 := by
    have pos : 0 < k := Nat.pos_of_dvd_of_pos
      (show k ∣ d^3 by rw [e]; exact dvd_mul_left _ _) (Nat.pow_pos hd)
    by_contra! h
    nlinarith only [e,big,Nat.mul_le_mul_left (p*(p+1)*r) (show 2 ≤ k by omega)]
  rw [hk,mul_one] at e
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (cp.mul_right x).gcd_eq_one)
    (show p*((p+1)*r) = d^3 by rw [e,mul_assoc])
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (cp.symm.mul_right y).gcd_eq_one)
    (show (p+1)*(p*r) = d^3 by rw [e]; ring)
  have uv : u+1 ≤ v := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    (by rw [←hu,←hv]; omega)
  nlinarith only [hu,hv,Nat.pow_le_pow_left uv 3,hp,Nat.zero_le u,Nat.zero_le (u^2)]

private theorem odd_half {a b : ℕ} (odd : ¬2 ∣ a)
    (h : a*2+2=b ∨ b+2=a*2) : a.Coprime b := by
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
  have d : a ∣ a*2 := dvd_mul_right _ _
  apply Nat.coprime_of_dvd
  intro p hp pa pb
  apply hp.not_dvd_one
  have two : p ∣ 2 := by
    rcases h with h|h
    · rw [←h] at pb
      exact (Nat.dvd_add_iff_right (pa.trans d)).mpr pb
    · have k := pa.trans d
      rw [←h] at k
      exact (Nat.dvd_add_iff_right pb).mpr k
  exact c.gcd_eq_one ▸ Nat.dvd_gcd pa two

theorem impossible {y d : ℕ} (hd : 0 < d) (le : d ≤ y)
    (a : y ∣ d^3) (b : y+1 ∣ d^3) (c : y+2 ∣ d^3) : False := by
  have hy : 0 < y := by omega
  have big : d^3 < y*(y+1)*(y+2) := by
    nlinarith only [Nat.pow_le_pow_left le 3,hy,Nat.zero_le (y^2)]
  have l : y.Coprime (y+1) := by simp
  have r : (y+1).Coprime (y+1+1) := by simp
  by_cases ev : 2 ∣ y
  · obtain ⟨s,hs⟩ := ev
    by_cases e : 2 ∣ s
    · have half : s+1 ∣ y+2 := ⟨2,by omega⟩
      have cop : (s+1).Coprime y := odd_half (by omega) (.inr (by omega))
      apply product hy hd a b (half.trans c) cop.symm (r.of_dvd_right half)
      rw [show y+2 = 2*(s+1) by omega] at big
      nlinarith only [big]
    · have half : s ∣ y := ⟨2,by omega⟩
      have cop : s.Coprime (y+2) := odd_half e (.inl (by omega))
      apply product (Nat.succ_pos y) hd b c (half.trans a) (l.symm.of_dvd_right half) cop.symm
      rw [hs] at big ⊢
      nlinarith only [big]
  · have q : y.Coprime (y+2) :=
      Nat.coprime_self_add_right.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr ev).symm
    have dv := (q.symm.mul_right r.symm).symm.mul_dvd_of_dvd_of_dvd
      (l.mul_dvd_of_dvd_of_dvd a b) c
    exact big.not_ge (Nat.le_of_dvd (Nat.pow_pos hd) dv)

end TripleCube

/-- No three consecutive positive larger entries can divide the cubes of an
earlier triple, even without any hypothesis about their prime supports. -/
theorem triple_cube {x y : ℕ} (lt : x < y) :
    ¬ (y ∣ x^3 ∧ y+1 ∣ (x+1)^3 ∧ y+2 ∣ (x+2)^3) := by
  rintro ⟨a,b,c⟩
  exact TripleCube.impossible (Nat.sub_pos_of_lt lt) (Nat.sub_le y x)
    (TripleCube.divides lt a)
    (by simpa using TripleCube.divides (by omega : x+1 < y+1) b)
    (by simpa using TripleCube.divides (by omega : x+2 < y+2) c)

#print axioms triple_cube
end ErdosWoods.Three.Benelux
