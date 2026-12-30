import Three.BeneluxEvenCentre
import Three.BeneluxTripleParity

/-!
# Four endpoint primes from halved adjacent pairs

When the even endpoints have matching valuations at two up to the
first bit after halving, the halves form a matching adjacent pair.
Every center prime lies in the fresh part of this pair's gap.
A column with only one prime would force the fresh part to be one.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem halve {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (same : (2*a).primeFactors = (2*b).primeFactors) (align : a%2=b%2) :
    a.primeFactors=b.primeFactors := by
  ext p
  by_cases eq : p=2
  · subst p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨h,d,_⟩ => ⟨h,by omega,hb.ne'⟩,fun ⟨h,d,_⟩ => ⟨h,by omega,ha.ne'⟩⟩
  rw [Nat.primeFactors_mul (by decide) ha.ne', Nat.primeFactors_mul (by decide) hb.ne',
    Nat.prime_two.primeFactors] at same
  simpa [eq] using (show p ∈ ({2} : Finset ℕ) ∪ a.primeFactors ↔
    p ∈ ({2} : Finset ℕ) ∪ b.primeFactors by rw [same])

/-- Halving preserves both supports. A center prime of the old triple
is a new prime of the halved pair's gap. -/
theorem half_match {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (same : ∀ i < 3, (2*a+i).primeFactors = (2*b+i).primeFactors)
    (align : a%2=b%2) :
    a.primeFactors=b.primeFactors ∧
    (a+1).primeFactors=(b+1).primeFactors ∧
    (∀ p ∈ (2*a+1).primeFactors, p ∣ fresh a b) := by
  refine ⟨halve ha (by omega) (same 0 (by decide)) align,
    halve (by omega) (by omega) ?_ (by omega),?_⟩
  · simpa only [mul_add,mul_one] using same 2 (by decide)
  intro p hp
  obtain ⟨pr,da,_⟩ := Nat.mem_primeFactors.mp hp
  have db := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).subset hp)
  have ne : ¬p ∣ 2 := by
    intro t
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left t a)).mpr da)
  have gap : p ∣ b-a := by
    have e : p ∣ (2*b+1)-(2*a+1) := Nat.dvd_sub db da
    rw [Nat.add_sub_add_right,←Nat.mul_sub] at e
    exact (pr.dvd_mul.mp e).resolve_left ne
  have nb : ¬p ∣ b := fun t =>
    pr.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right t 2)).mpr db)
  have nb' : ¬p ∣ b+1 := by
    intro t
    have h : p ∣ 2*b+1+1 := by
      rw [show 2*b+1+1=2*(b+1) by omega]
      exact dvd_mul_of_dvd_right t _
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right db).mpr h)
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨pr.mem_primeFactors gap (by omega),nb,nb'⟩)

theorem half_primes {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (same : ∀ i < 3, (2*a+i).primeFactors = (2*b+i).primeFactors)
    (align : a%2=b%2) :
    2 ≤ a.primeFactors.card ∧ 2 ≤ (a+1).primeFactors.card := by
  obtain ⟨l,r,d⟩ := half_match ha lt same align
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show 2*a+1 ≠ 1 by omega)
  have dv := d p (hp.mem_primeFactors dp (by omega))
  have both (i : ℕ) (hi : i < 2) : 2 ≤ (a+i).primeFactors.card := by
    by_contra! sm
    rw [single_prime_fresh ha lt l r hi (by omega)] at dv
    exact hp.not_dvd_one dv
  exact ⟨both 0 (by decide),both 1 (by decide)⟩

/-- The endpoints require four distinct primes in any match aligned
modulo four, whether or not the smaller numbers divide the larger ones. -/
theorem aligned_four {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (align : x%4=y%4) : 4 ≤ (x*(x+2)).primeFactors.card := by
  by_cases odd : x%2=1
  · have f := four_endpoint_primes hx lt same odd
    rw [Nat.primeFactors_mul (Nat.gcd_pos_of_pos_left _ hx).ne'
      (Nat.gcd_pos_of_pos_left _ (by omega)).ne',Nat.primeFactors_gcd hx.ne' (hx.trans lt).ne',
      Nat.primeFactors_gcd (by omega) (by omega),←same 2 (by decide),
      ←(show x.primeFactors=y.primeFactors from same 0 (by decide)),
      Finset.inter_self,Finset.inter_self] at f
    rwa [Nat.primeFactors_mul hx.ne' (by omega)]
  obtain ⟨a,rfl⟩ : 2 ∣ x := by omega
  obtain ⟨b,rfl⟩ : 2 ∣ y := by omega
  obtain ⟨h,k⟩ := half_primes (by omega) (by omega) same (by omega)
  have cop : a.Coprime (a+1) := by simp
  have dv : a*(a+1) ∣ (2*a)*(2*a+2) :=
    Nat.mul_dvd_mul (dvd_mul_left _ _) (by rw [show 2*a+2=2*(a+1) by omega];exact dvd_mul_left _ _)
  have ge : 4 ≤ (a*(a+1)).primeFactors.card := by
    rw [Nat.primeFactors_mul (by omega) (by omega),
      Finset.card_union_of_disjoint cop.disjoint_primeFactors]
    omega
  exact ge.trans (Finset.card_le_card (Nat.primeFactors_mono dv
    (Nat.mul_ne_zero (by omega) (by omega))))

theorem dividing_four {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2) : 4 ≤ (x*(x+2)).primeFactors.card := by
  by_cases odd : x%2=1
  · have eq : x%4=y%4 := by
      have d : 4 ∣ y-x := by
        have e := triple_mod_eight hx (hx.trans lt) same
        omega
      omega
    exact aligned_four hx lt same eq
  apply aligned_four hx lt same
  rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with d|d
  · have := d.trans l;omega
  have := d.trans r;omega

#print axioms aligned_four
#print axioms dividing_four
end ErdosWoods.Three.Benelux.Shared
