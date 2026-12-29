import Three.BeneluxCenterSeven
import Three.BeneluxTripleParity

/-!
# The cofactor at a center prime of large multiplicity

Write X = p^e T for a prime at which the valuation more than septuples.
Then 2V+(s-2)=sX², where V=Y/X is divisible by p^(6e+1). After
removing p^(2e) the remaining cofactor of s-2 is twice a square modulo
p^(2e). Forgetting T leaves a condition on the multiplier s alone.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem cofactor {X V s p e T : ℕ} (hp : 0 < p)
    (hs : 2 ≤ s) (expr : 2*V + (s-2) = s*X^2)
    (hX : X = p^e*T) (hv : p^(6*e+1) ∣ V) :
    ∃ A : ℕ, s = 2 + p^(2*e)*A ∧ A ≡ s*T^2 [MOD p^(4*e+1)] ∧
      A ≡ 2*T^2 [MOD p^(2*e)] := by
  have split : s*X^2 = p^(2*e)*(s*T^2) := by
    rw [hX, mul_pow, ←pow_mul, mul_comm e 2]
    ring
  obtain ⟨z,hz⟩ := hv
  rw [hz, show 6*e+1 = 2*e+(4*e+1) by omega, pow_add] at expr
  rw [split, show 2 * (p^(2*e)*p^(4*e+1)*z) = p^(2*e)*(p^(4*e+1)*(2*z)) by ring] at expr
  obtain ⟨A,ha⟩ : p^(2*e) ∣ s-2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right _ (p^(4*e+1)*(2*z)))).mpr
    rw [expr]
    exact dvd_mul_right _ _
  have sa : s = 2 + p^(2*e)*A := by omega
  rw [ha, ←mul_add] at expr
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp) expr
  have m : A ≡ s*T^2 [MOD p^(4*e+1)] := by rw [←h]; simp [Nat.ModEq]
  have n : s ≡ 2 [MOD p^(2*e)] := by rw [sa]; simp [Nat.ModEq]
  exact ⟨A,sa,m,(m.of_dvd (pow_dvd_pow p (by omega))).trans (n.mul_right _)⟩

private theorem large_prime {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (same : X.primeFactors = Y.primeFactors) (gap : ¬Y ∣ X^7) :
    ∃ p : ℕ, p.Prime ∧ p ∣ X ∧ 7*X.factorization p < Y.factorization p := by
  by_contra! all
  apply gap
  rw [←Nat.factorization_le_iff_dvd hy.ne' (Nat.pow_pos hx).ne', Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p ∈ Y.primeFactors
  · exact all p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors (same.symm.subset h))
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
  rw [h]
  exact Nat.zero_le _

/-- The center prime also gives a test on the multiplier alone. At an odd
prime, A is a unit and has the quadratic character of 2. At 2, the
valuation of s−2 is odd and at least seven, with odd part 1 modulo 8. -/
theorem centre_residue {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ p e T A : ℕ, p.Prime ∧ 0 < e ∧ x+1 = p^e*T ∧ ¬p ∣ T ∧
      s = 2 + p^(2*e)*A ∧ A ≡ s*T^2 [MOD p^(4*e+1)] ∧ A ≡ 2*T^2 [MOD p^(2*e)] ∧
      (p ≠ 2 → ¬p ∣ A) ∧ (p = 2 → 3 ≤ e ∧ A%16 = 2) := by
  obtain ⟨p,hp,px,up⟩ := large_prime (by omega) (by omega) (same 1 (by decide))
    (Dividing.center_seven hx lt same l m r)
  have low : 2 ≤ s := by
    obtain ⟨t,ht,et⟩ := dividing_gap hx lt same l m r
    have : s = t := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans et)
    omega
  let e := (x+1).factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) px
  obtain ⟨T,hT⟩ : p^e ∣ x+1 := Nat.ordProj_dvd _ _
  have nt : ¬p ∣ T := by
    intro bad
    have dv : p^(e+1) ∣ x+1 := by rw [hT,pow_succ]; exact Nat.mul_dvd_mul_left _ bad
    have imp : e+1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp dv
    omega
  obtain ⟨V,hV⟩ := m
  have nv : V ≠ 0 := by rintro rfl; simp at hV
  have hv : p^(6*e+1) ∣ V := by
    rw [hp.pow_dvd_iff_le_factorization nv]
    rw [hV,Nat.factorization_mul (by omega) nv,Finsupp.add_apply] at up
    unfold e
    omega
  have ev : 2*V + (s-2) = s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    have t : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
    have u := congrArg (fun z : ℕ => (x+1)*z) (Nat.sub_add_cancel low)
    linarith only [hV,t,u]
  obtain ⟨A,sa,res',res⟩ := cofactor hp.pos low ev hT hv
  refine ⟨p,e,T,A,hp,he,hT,nt,sa,res',res,?_,?_⟩
  · intro odd da
    have d : p ∣ 2*T^2 := (res.dvd_iff (dvd_pow_self _ (by omega))).mp da
    rcases hp.dvd_mul.mp d with two|t
    · exact odd (((Nat.dvd_prime Nat.prime_two).mp two).resolve_left hp.ne_one)
    exact nt (hp.dvd_of_dvd_pow t)
  · intro two
    have cross := triple_mod_eight (by omega : 0 < x) (by omega : 0 < y) same
    have dy : 8 ∣ y+1 := by
      have d : p^3 ∣ y+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by unfold e at he; omega)
      rw [two] at d
      exact d
    have ge : 3 ≤ e := by
      apply (hp.pow_dvd_iff_le_factorization (by omega : x+1 ≠ 0)).mp
      rw [two] at px ⊢
      norm_num
      omega
    have small : A ≡ 2*T^2 [MOD 16] := by
      rw [two] at res
      exact res.of_dvd (pow_dvd_pow 2 (show 4 ≤ 2*e by omega))
    rw [two] at nt
    have sub : T%16 ≡ T [MOD 16] := Nat.mod_mod _ _
    have h := (sub.pow 2).mul_left 2
    have test : ∀ i : Fin 16, ¬2 ∣ i.val → 2*i.val^2 % 16 = 2 := by decide
    refine ⟨ge,?_⟩
    exact Eq.trans (small.trans h.symm) (test ⟨T%16,Nat.mod_lt _ (by decide)⟩ (by simp;omega))

#print axioms centre_residue
end ErdosWoods.Three.Benelux.Shared
