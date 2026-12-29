import Three.BeneluxTripleParity
import Three.BeneluxTightOrdinary

/-!
# Powers of two in the exact even gap

One endpoint is twice an odd number. The power of two in twice the
gap must therefore come from this single factor of two and the other
endpoint. Jacobi reciprocity controls triples in different classes
modulo eight.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight

private theorem cancel {a b c n : ℕ} (ha : 2 ∣ a) (ha' : ¬4 ∣ a)
    (hb : ¬2 ∣ b) (h : 2*2^n ∣ a*b*c) : 2^n ∣ c := by
  obtain ⟨t,rfl⟩ := ha
  have odd : ¬2 ∣ t := fun d => ha' (Nat.mul_dvd_mul_left 2 d)
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).mul_right
    (Nat.prime_two.coprime_iff_not_dvd.mpr hb)
  rw [mul_assoc 2 t, mul_assoc 2] at h
  exact (cp.pow_left n).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) h)

theorem dyadic {x y n : ℕ} (lt : x < y)
    (gap : 2 ∣ y ∧ x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) = 2*(y-x))
    (dv : 2^n ∣ y-x) :
    (2^n ∣ x ∧ 2^n ∣ y) ∨ (2^n ∣ x+2 ∧ 2^n ∣ y+2) := by
  have ey := gap.1
  by_cases nn : n=0
  · simp [nn]
  have d : 2 ∣ y-x := (dvd_pow_self 2 nn).trans dv
  have h : 2*2^n ∣ x*(x+1)*(x+2) := by
    apply (Nat.mul_dvd_mul_left 2 dv).trans
    rw [← gap.2]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)
  by_cases four : 4 ∣ x
  · rw [show x*(x+1)*(x+2) = (x+2)*(x+1)*x by ring] at h
    have hit := cancel (by omega) (by omega) (by omega) h
    exact .inl ⟨hit, by simpa only [Nat.sub_add_cancel lt.le] using dvd_add dv hit⟩
  have hit := cancel (by omega) (by omega) (by omega) h
  exact .inr ⟨hit, by simpa only [← add_assoc,Nat.sub_add_cancel lt.le] using dvd_add dv hit⟩

theorem residues_44 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    (x%8 = 0 ∨ x%8 = 6) ∧ (y%8 = 0 ∨ y%8 = 6) := by
  have gap := gap_44 hx lt same hi hj hk ij jk ik sq cube seven back
  rcases triple_mod_eight hx (hx.trans lt) same with same8|other
  · have h := dyadic (n:=3) lt gap (by omega)
    omega
  omega

#print axioms dyadic
#print axioms residues_44
end ErdosWoods.Three.Benelux.Tight
