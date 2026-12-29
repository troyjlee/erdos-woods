import Three.BeneluxOverlapTwo

/-!
# Columns with no odd-prime parity changes

Two columns with this property have different square classes by the
Pell argument. Their classes must therefore be exactly 1 and 2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Overlap

def FixedOdd (X Y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → X.factorization p % 2 = Y.factorization p % 2

theorem parity_change {X Y b d p : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (eq : b^2*d = X*Y) (sf : Squarefree d) (hp : p.Prime) (pd : p ∣ d) :
    X.factorization p % 2 ≠ Y.factorization p % 2 := by
  have h := congrArg (fun n : ℕ => n.factorization p) eq
  have bn : b ≠ 0 := by intro e; simp [e,hx.ne',hy.ne'] at eq
  change (b^2*d).factorization p = (X*Y).factorization p at h
  rw [Nat.factorization_mul (by positivity) sf.ne_zero,
    Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.add_apply,Nat.factorization_eq_one_of_squarefree sf hp pd] at h
  simp only [Finsupp.smul_apply,smul_eq_mul] at h
  omega

theorem fixed_class {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y) (h : FixedOdd X Y) :
    ∃ b d : ℕ, b^2*d = X*Y ∧ (d=1 ∨ d=2) := by
  obtain ⟨b,d,eq,sf⟩ := exists_sq_mul_squarefree (X*Y)
  refine ⟨b,d,eq,(Nat.dvd_prime Nat.prime_two).mp ?_⟩
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff (by decide)]
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have pp : p = 2 := by
    by_contra bad
    exact parity_change hx hy eq sf pr (Nat.dvd_of_mem_primeFactors hp)
      (h p pr (by have := pr.two_le; omega))
  exact Nat.mem_primeFactors.mpr ⟨pr,by rw [pp],by decide⟩

private theorem separate {x y i j a b d e : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (a₁ : a^2*d = (x+i)*(y+i)) (b₁ : b^2*e = (x+j)*(y+j)) : d ≠ e := by
  rintro rfl
  rcases lt_or_gt_of_ne ne with u | u
  · exact positions hx lt same u hj ⟨a*b*d,by rw [←a₁,←b₁];ring⟩
  · exact positions hx lt same u hi ⟨a*b*d,by rw [←a₁,←b₁];ring⟩

theorem two_fixed {x y i j : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (f : FixedOdd (x+i) (y+i)) (g : FixedOdd (x+j) (y+j)) :
    (IsSquare ((x+i)*(y+i)) ∧ ∃ b : ℕ, b^2*2 = (x+j)*(y+j)) ∨
    (IsSquare ((x+j)*(y+j)) ∧ ∃ a : ℕ, a^2*2 = (x+i)*(y+i)) := by
  obtain ⟨a,d,h,u⟩ := fixed_class (by omega) (by omega) f
  obtain ⟨b,e,k,v⟩ := fixed_class (by omega) (by omega) g
  have q := separate hx lt same hi hj ne h k
  rcases (show d=1 ∧ e=2 ∨ d=2 ∧ e=1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨⟨a,by rw [←h,mul_one,pow_two]⟩,b,k⟩
  · exact .inr ⟨⟨b,by rw [←k,mul_one,pow_two]⟩,a,h⟩

/-- In the absence of a twice-square column, two distinct odd
primes must change parity, in distinct columns. -/
theorem two_changes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (avoid : ∀ i < 3, ∀ a : ℕ, a^2*2 ≠ (x+i)*(y+i)) :
    ∃ i < 3, ∃ j < 3, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
    (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 ∧
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ p ≠ q ∧
    (x+j).factorization q % 2 ≠ (y+j).factorization q % 2 := by
  obtain ⟨i,hi,p,hp,big,diff⟩ := eleven hx lt same
  have hit {a r : ℕ} (ha : a < 3) (pr : r.Prime)
      (ne : (x+a).factorization r % 2 ≠ (y+a).factorization r % 2) : r ∣ x+a := by
    by_contra bad
    have miss := mt (same_div hx (hx.trans lt) same ha pr).mpr bad
    exact ne (by rw [Nat.factorization_eq_zero_of_not_dvd bad,
      Nat.factorization_eq_zero_of_not_dvd miss])
  have h : ∃ j < 3, j ≠ i ∧ ¬FixedOdd (x+j) (y+j) := by
    by_contra! bad
    obtain ⟨j,k,hj,hk,ji,ki,jk⟩ :
        ∃ j k : ℕ, j < 3 ∧ k < 3 ∧ j ≠ i ∧ k ≠ i ∧ j ≠ k := by
      interval_cases i
      · exact ⟨1,2,by decide⟩
      · exact ⟨0,2,by decide⟩
      · exact ⟨0,1,by decide⟩
    rcases two_fixed hx lt same hj hk jk (bad j hj ji) (bad k hk ki) with
      ⟨_,b,e⟩ | ⟨_,a,e⟩
    · exact avoid k hk b e
    · exact avoid j hj a e
  obtain ⟨j,hj,ji,f⟩ := h
  unfold FixedOdd at f
  push Not at f
  obtain ⟨q,hq,qb,cf⟩ := f
  refine ⟨i,hi,j,hj,Ne.symm ji,p,hp,big,diff,q,hq,qb,?_,cf⟩
  rintro rfl
  have pi := hit hi hp diff
  have pj := hit hj hp cf
  rcases lt_or_gt_of_ne ji with w|w
  · have hd : p ∣ i-j := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub pi pj
    have := Nat.le_of_dvd (by omega : 0 < i-j) hd
    omega
  · have hd : p ∣ j-i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub pj pi
    have := Nat.le_of_dvd (by omega : 0 < j-i) hd
    omega

#print axioms two_changes
end ErdosWoods.Three.Benelux.Overlap
