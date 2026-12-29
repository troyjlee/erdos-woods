import Three.BeneluxTightFinite
import Three.BeneluxTightCases

/-!
# No common reverse exponent 41 under forward exponents 2, 3, 7

The square, cube and seventh power may occur in any order. The height
estimates, residual bounds and exhaustive quotient checks together
exclude a common reverse exponent of 41. In particular, a prime must
lose more than a factor of 41 in multiplicity.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight

theorem reverse_41 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ¬ (x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) := by
  intro back
  have high := (height hx lt same hi hj hk ij jk ik sq cube seven).1
  obtain ⟨sc,cc⟩ := short_quotients hx lt high.le hi hj hk ij jk ik sq cube seven back
  obtain ⟨A,r,D,I,C,t,E,J,d,K,L,u,v,test,ks,ls,ai,hR,cj,hS⟩ :=
    joint_of_caps hx lt same hi hj hk ij jk ik sq cube seven back sc cc
      (uniform_height hx lt hi hj ij sq cube)
  exact no_joint u v test ks ls ai hR cj hS

theorem large_drop {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    ∃ s < 3, ∃ p ∈ (x+s).primeFactors,
      0 < (y+s).factorization p ∧ 41*(y+s).factorization p < (x+s).factorization p ∧
      p^42 ∣ x+s := by
  by_contra bad
  have cap (s : ℕ) (hs : s < 3) : x+s ∣ (y+s)^41 := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.pow_pos (by omega)).ne',
      Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply,smul_eq_mul]
    by_cases mem : p ∈ (x+s).primeFactors
    · have pos := (same s hs).subset mem
      rw [←Nat.support_factorization,Finsupp.mem_support_iff] at pos
      by_contra! drop
      apply bad
      refine ⟨s,hs,p,mem,by omega,drop,?_⟩
      exact ((Nat.prime_of_mem_primeFactors mem).pow_dvd_iff_le_factorization
        (by omega)).mpr (by omega)
    · rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at mem
      rw [mem]
      exact Nat.zero_le _
  exact reverse_41 hx lt same hi hj hk ij jk ik sq cube seven ⟨cap i hi,cap j hj,cap k hk⟩

#print axioms reverse_41
#print axioms large_drop
end ErdosWoods.Three.Benelux.Tight
