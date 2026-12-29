import Three.BeneluxDependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cubic caps with only one divisible position

If the successor divides its partner, while the first larger entry divides
the cube of its partner, there is a short list of possibilities even
without a support hypothesis. The nontrivial alternative has different
supports. In the other orientation only powers arise.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Mixed

/-- The exceptional factorization is
$(m(m-1))^3=m^3(m-1)^3$, where $m(m-1)+1$ divides $m^3+1$. -/
theorem first_cubic {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (right : a+1 ∣ b+1) (cap : b ∣ a^3) :
    b = a^3 ∨ ∃ t : ℕ, 1 < t ∧ a = t*(t+1) ∧ b = (t+1)^3 := by
  obtain ⟨m, hm⟩ := (show a+1 ∣ b-a by simpa using Nat.dvd_sub right (dvd_refl (a+1)))
  have hb : b = a + (a+1)*m := by omega
  have pm : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_left _ _)
    (Nat.sub_pos_of_lt lt)
  obtain ⟨k,hk⟩ := cap
  have pk : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ _)
    (Nat.pow_pos ha)
  by_cases unit : k = 1
  · exact Or.inl (by simpa [unit] using hk.symm)
  have hk' : a+1 ∣ k-1 := by
    have h₁ : a+1 ∣ a^3+1 := by
      refine ⟨a*(a-1)+1, ?_⟩
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le ha
      rw [hu, Nat.add_sub_cancel_left]
      ring
    have h₂ := Nat.dvd_sub (dvd_mul_of_dvd_left right k) h₁
    rwa [add_mul,one_mul,←hk,Nat.add_sub_add_left] at h₂
  obtain ⟨l, hl⟩ := hk'
  have he : k = 1 + (a+1)*l := by omega
  have pl : 0 < l := by
    by_contra! h
    simp [show l=0 by omega] at he
    contradiction
  have eq : a*a = m*(l+1) + a*(1+l*(m+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
    rw [he,hb] at hk
    nlinarith only [hk]
  have div : a ∣ m*(l+1) :=
    (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr (eq ▸ dvd_mul_right a a)
  have high : m*l < a := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    nlinarith only [eq, ha, Nat.zero_le (m*l), Nat.zero_le (a*l), Nat.zero_le m]
  have gap : m*(l+1) = a := by
    obtain ⟨u,hu⟩ := div
    have p : 0 < u := Nat.pos_of_dvd_of_pos (by rw [hu]; exact dvd_mul_left _ _)
      (Nat.mul_pos pm (Nat.succ_pos l))
    have h : u < 2 := by
      by_contra! h
      nlinarith only [hu, high, Nat.mul_le_mul_left a h, Nat.le_mul_of_pos_right m pl]
    simpa [show u=1 by omega] using hu
  have g : a = 1 + (1 + l*(m+1)) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [gap] at eq
    nlinarith only [eq]
  have mval : m = l+2 := by nlinarith only [g, gap]
  right
  refine ⟨l+1, by omega, ?_, ?_⟩
  · rw [← gap, mval]; ring
  · rw [hb,←gap,mval]; ring

/-- If the first entry divides its partner, a cubic cap on the second
entry forces an actual square or cube. -/
theorem second_cubic {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a ∣ b) (cap : b+1 ∣ (a+1)^3) :
    b+1 = (a+1)^2 ∨ b+1 = (a+1)^3 := by
  obtain ⟨m, hm⟩ := Nat.dvd_sub left (dvd_refl a)
  have hb : b = a + a*m := by omega
  have pm : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_left _ _)
    (Nat.sub_pos_of_lt lt)
  obtain ⟨k,hk⟩ := cap
  have pk : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.succ_pos a))
  by_cases unit : k = 1
  · exact Or.inr (by simpa [unit] using hk.symm)
  have hk' : a ∣ k-1 := by
    have h₁ : (a+1)^3 = a*(a^2+3*a+3)+1 := by ring
    have h₂ : k-1 = a*(a^2+3*a+3) - b*k := by
      rw [hk,add_mul,one_mul] at h₁
      omega
    rw [h₂]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left left _)
  obtain ⟨l, hl⟩ := hk'
  have he : k = 1 + a*l := by omega
  have pl : 0 < l := by
    by_contra! h
    simp [show l=0 by omega] at he
    contradiction
  by_cases one : l = 1
  · left
    rw [he,one,mul_one,add_comm 1 a, pow_succ] at hk
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos a) hk.symm
  have low : 2 ≤ l := by omega
  have eq : (a+1)*(a+2) = m + l*(a+1+a*m) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [he,hb] at hk
    nlinarith only [hk]
  have upper : m*l < a+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    nlinarith only [eq, pm, Nat.mul_le_mul_right (a+1) low]
  have div : a+1 ∣ m*(l-1) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right (a+1) (a+2))).mpr
    rw [show m*(l-1) + (a+1)*(a+2) = (a+1)*((1+m)*l) by
      rw [eq, Nat.mul_sub, mul_one]
      have h := Nat.le_mul_of_pos_right m pl
      have add : m*l-m + m = m*l := Nat.sub_add_cancel h
      nlinarith only [add]]
    exact dvd_mul_right _ _
  have big := Nat.le_of_dvd (Nat.mul_pos pm (show 0 < l-1 by omega)) div
  exact False.elim (upper.not_ge (big.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))


/-- One divisible column suffices for classification if the larger
entry in the other column divides the cube of the smaller one. -/
theorem classification {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (cap : (a+1 ∣ b+1 ∧ b ∣ a^3) ∨ (a ∣ b ∧ b+1 ∣ (a+1)^3)) :
    b+1 = (a+1)^2 ∧ (∃ k : ℕ, a+2 = 2^k) ∧ fresh a b = 1 := by
  have dep : ∃ i m : ℕ, i < 2 ∧ (a+i)^m = (b+i)^1 := by
    rcases cap with ⟨dv,h⟩ | ⟨dv,h⟩
    · rcases first_cubic ha lt dv h with h | ⟨t, ht, h₁, h₂⟩
      · exact ⟨0,3,by decide,by simp [h]⟩
      obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
      have pa : p ∣ a := by rw [h₁]; exact dvd_mul_of_dvd_left hpt _
      have pb := Nat.dvd_of_mem_primeFactors
        (left.subset (Nat.mem_primeFactors.mpr ⟨hp, pa, ha.ne'⟩))
      rw [h₂] at pb
      exact False.elim (hp.not_dvd_one
        ((Nat.dvd_add_iff_right hpt).mpr (hp.dvd_of_dvd_pow pb)))
    · rcases second_cubic ha lt dv h with h | h
      · exact ⟨1,2,by decide,by rw [pow_one,h]⟩
      · exact ⟨1,3,by decide,by rw [pow_one,h]⟩
  obtain ⟨i,m,hi,he⟩ := dep
  exact dependent_classification ha lt left.symm.subset right.symm.subset hi
    (.inr (by decide)) he

/-- In either orientation a nondividing column opposite a divisible
one has a prime whose valuation more than triples. -/
theorem growth {a b i : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (hi : i < 2) (miss : ¬a+i ∣ b+i) (other : a+(1-i) ∣ b+(1-i)) :
    ∃ p ∈ (a+i).primeFactors, 3*(a+i).factorization p < (b+i).factorization p := by
  have same : (a+i).primeFactors = (b+i).primeFactors := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact left
    · exact right
  have nc : ¬b+i ∣ (a+i)^3 := by
    intro cap
    have sq : b+1 = (a+1)^2 := by
      apply (classification ha lt left right ?_).1
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨other, cap⟩
      · exact Or.inr ⟨other, cap⟩
    apply miss
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have hh : b = a*(a+2) := by nlinarith only [sq]
      simpa only [hh, add_zero] using dvd_mul_right a (a+2)
    · rw [sq,pow_two]
      exact dvd_mul_right _ _
  by_contra! no
  apply nc
  rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.pow_pos (by omega)).ne',
    Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases h : p ∈ (a+i).primeFactors
  · exact no p h
  rw [same,← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
  rw [h]
  exact Nat.zero_le _

#print axioms classification
#print axioms growth

end ErdosWoods.Three.Benelux.Mixed
