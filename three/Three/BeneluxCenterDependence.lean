import Three.BeneluxRecipPower

/-!
# Multiplicative dependence at an even multiplier

For X > 1, N > 1, consider V + N = (N+1)X². If V and N are
multiplicatively dependent, V = X⁴. This classification of the
center equation uses no conditions on the two adjacent positions.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem common_base {X p j k : ℕ} (hx : 1 < X) (big : 1 < p^j)
    (eq : p^k+p^j=(p^j+1)*X^2) : p^k=X^4 := by
  have lt : p^j < p^k := by
    have h := Nat.mul_le_mul_left (p^j+1) (Nat.pow_le_pow_left (show 2 ≤ X by omega) 2)
    linarith only [h,eq,big]
  have pp : 0 < p := by
    by_contra! e
    have h := Nat.pow_le_pow_left (by omega : p ≤ 1) j
    rw [one_pow] at h
    omega
  have jk : j < k := by
    by_contra! e
    exact lt.not_ge (Nat.pow_le_pow_right pp e)
  have pd : p ∣ p^j := dvd_pow_self _ (by intro f; rw [f,pow_zero] at big;omega)
  have res : p^k ≡ 1 [MOD p^j+1] := by
    apply Nat.ModEq.add_right_cancel' (p^j)
    rw [eq,add_comm 1]
    simp [Nat.ModEq]
  have square := quotient_square_index big res
  have cp : (p^j).Coprime (p^j+1) := by simp
  have d : p^j ∣ X^2 := cp.dvd_of_dvd_mul_left
    (by rw [←eq];exact dvd_add (pow_dvd_pow _ jk.le) (dvd_refl _))
  obtain ⟨B,hB⟩ := (show p^j ∣ X^2 from d)
  have cut : p^(k-j)+1=(p^j+1)*B := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p^j)
    rw [mul_add,←pow_add,Nat.add_sub_of_le jk.le,mul_one,eq,hB]
    ring
  have co : (p^j).Coprime B := by
    have e : p.Coprime (p^(k-j)+1) := Nat.Coprime.of_dvd_left
      (dvd_pow_self p (by omega : k-j ≠ 0)) (by simp)
    rw [cut] at e
    exact (e.of_dvd_right (dvd_mul_left _ _)).pow_left j
  obtain ⟨m,hm⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) hB.symm
  have hm0 : 0 < m := by by_contra! f;rw [show m=0 by omega] at hm;norm_num at hm;omega
  have div : m ∣ X := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← hm];exact d)
  have supp (q : ℕ) (hq : q.Prime) (dq : q ∣ p^k) : q ∣ X :=
    hq.dvd_of_dvd_pow (((hq.dvd_of_dvd_pow dq).trans pd).trans d)
  rw [hm] at eq
  exact centre_rigid hm0 (by omega) eq supp div square

theorem even_dependence {X V N : ℕ} (hx : 1 < X) (hu : 1 < N)
    (eq : V+N=(N+1)*X^2) :
    (∃ i j : ℕ, (i ≠ 0 ∨ j ≠ 0) ∧ V^i=N^j) ↔ N=X^2 ∧ V=X^4 := by
  constructor
  · rintro ⟨i,j,ne,pow⟩
    obtain ⟨p,hv,hn⟩ := Nat.exists_eq_pow_of_pow_eq_pow ne pow
    have ve : V=X^4 := by
      rw [hv]
      exact common_base (j:=i / i.gcd j) hx (by rwa [←hn]) (by rwa [←hv,←hn])
    refine ⟨?_,ve⟩
    have h : (N:ℤ)*((X:ℤ)^2-1)=(X:ℤ)^2*((X:ℤ)^2-1) := by
      rw [ve] at eq
      zify at eq
      linarith only [eq]
    have nh : (X:ℤ)^2-1 ≠ 0 := by nlinarith [show 1 < (X:ℤ) by omega]
    exact_mod_cast mul_right_cancel₀ nh h
  rintro ⟨rfl,rfl⟩
  exact ⟨1,2,by decide,by ring⟩

theorem even_independent {x y V N : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (mid : y+1=(x+1)*V) (hn : 1 < N)
    (gap : y-x=x*(x+1)*(x+2)*(N+1)) {i j : ℕ} (ne : i ≠ 0 ∨ j ≠ 0) :
    V^i ≠ N^j := by
  intro e
  have eq : V+N=(N+1)*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [mid,gap,Nat.sub_add_cancel lt.le]
  obtain ⟨_,v⟩ := (even_dependence (by omega) hn eq).mp ⟨i,j,ne,e⟩
  apply centre_ne (m:=5) (n:=1) (by omega) lt same (by decide)
  rw [pow_one,mid,v,←pow_succ']

#print axioms even_dependence
#print axioms even_independent
end ErdosWoods.Three.Benelux.Shared
