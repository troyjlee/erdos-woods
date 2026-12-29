import Three.BeneluxOverlapThird

/-!
# A single odd prime changing multiplicity parity

In this case the columns can be ordered with square classes 1, 2, p.
The unique odd prime is at least 31 in the crossed case, and at
least 73 in the aligned case.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.Benelux.Overlap

/-- No odd prime other than p changes multiplicity parity. -/
def Only (x y p : ℕ) : Prop :=
  ∀ k < 3, ∀ q : ℕ, q.Prime → 2 < q →
    (x+k).factorization q % 2 ≠ (y+k).factorization q % 2 → q = p

theorem factor_at {x y p j : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (hj : j < 3) (pr : p.Prime)
    (diff : (x+j).factorization p % 2 ≠ (y+j).factorization p % 2) : p ∣ x+j := by
  by_contra bad
  have miss := mt (same_div hx (hx.trans lt) same hj pr).mpr bad
  exact diff (by rw [Nat.factorization_eq_zero_of_not_dvd bad,
    Nat.factorization_eq_zero_of_not_dvd miss])

/-- The single exceptional prime gives an ordering of all three square classes. -/
theorem single {x y p : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (one : Only x y p) :
    p.Prime ∧ ∃ i j k a b c : ℕ, i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a^2=(x+i)*(y+i) ∧ b^2*2=(x+j)*(y+j) ∧ c^2*p=(x+k)*(y+k) ∧
      ((x%8 = y%8 ∧ p%24=1 ∧ 73 ≤ p) ∨ (x%8 ≠ y%8 ∧ k=1 ∧ p%24=7 ∧ 31 ≤ p)) := by
  obtain ⟨k,hk,q,hq,big,diff⟩ := eleven hx lt same
  have qp := one k hk q hq (by omega) diff
  subst q
  have kp := factor_at hx lt same hk hq diff
  have other (i : ℕ) (hi : i < 3) (ne : i ≠ k) : FixedOdd (x+i) (y+i) := by
    intro r hr gr
    by_contra d
    have rp := one i hi r hr gr d
    subst r
    have ip := factor_at hx lt same hi hr d
    rcases lt_or_gt_of_ne ne with h|h
    · have f : p ∣ k-i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub kp ip
      have := Nat.le_of_dvd (by omega : 0 < k-i) f
      omega
    · have f : p ∣ i-k := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub ip kp
      have := Nat.le_of_dvd (by omega : 0 < i-k) f
      omega
  have ordered : ∃ i j a b : ℕ, i < 3 ∧ j < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a^2=(x+i)*(y+i) ∧ b^2*2=(x+j)*(y+j) := by
    obtain ⟨i,j,hi,hj,ij,ik,jk⟩ :
        ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      interval_cases k
      · exact ⟨1,2,by decide⟩
      · exact ⟨0,2,by decide⟩
      · exact ⟨0,1,by decide⟩
    rcases two_fixed hx lt same hi hj ij (other i hi ik) (other j hj jk) with
      ⟨⟨a,ea⟩,b,eb⟩ | ⟨⟨a,ea⟩,b,eb⟩
    · exact ⟨i,j,a,b,hi,hj,ij,ik,jk,by rw [pow_two,ea],eb⟩
    · exact ⟨j,i,a,b,hj,hi,ij.symm,jk,ik,by rw [pow_two,ea],eb⟩
  obtain ⟨i,j,a,b,hi,hj,ij,ik,jk,ea,eb⟩ := ordered
  obtain ⟨c,d,eq,sf⟩ := exists_sq_mul_squarefree ((x+k)*(y+k))
  have rem := remaining hx lt same hi hj hk ij ik jk ea eb eq sf
  have dd : d ∣ p := by
    rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff hq.ne_zero]
    intro r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    have gr : 2 < r := by
      by_contra bad
      have z : r = 2 := by have := pr.two_le;omega
      have := Nat.dvd_of_mem_primeFactors hr; rw [z] at this
      omega
    have e := one k hk r pr gr (parity_change (by omega) (by omega) eq sf pr
      (Nat.dvd_of_mem_primeFactors hr))
    exact Nat.mem_primeFactors.mpr ⟨pr,by rw [e],hq.ne_zero⟩
  have de : d = p := by
    rcases (Nat.dvd_prime hq).mp dd with h|h
    · rw [h,mul_one] at eq
      have u : c ≠ 0 := by
        have : 0 < (x+k)*(y+k) := Nat.mul_pos (by omega) (by omega)
        intro zero;rw [zero] at eq;norm_num at eq;omega
      have v := congrArg (fun n : ℕ => n.factorization p) eq
      change (c^2).factorization p = ((x+k)*(y+k)).factorization p at v
      rw [Nat.factorization_pow, Nat.factorization_mul (by omega) (by omega),
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at v
      omega
    exact h
  subst d
  refine ⟨hq,i,j,k,a,b,c,hi,hj,hk,ij,ik,jk,ea,eb,eq,?_⟩
  rcases rem with ⟨aligned,r⟩|⟨cross,e,r⟩
  · have ne : p ≠ 25 := by rintro rfl; exact (by decide : ¬Nat.Prime 25) hq
    have ne' : p ≠ 49 := by rintro rfl; exact (by decide : ¬Nat.Prime 49) hq
    exact .inl ⟨aligned,r,by omega⟩
  · exact .inr ⟨cross,e,r,by omega⟩

#print axioms single
end ErdosWoods.Three.Benelux.Overlap
