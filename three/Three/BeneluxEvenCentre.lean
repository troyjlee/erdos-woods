import Three.BeneluxCentreMinor
import Three.BeneluxReducedSpread

/-!
# A lower bound for the valuation determinant at even two-prime centres

Both odd endpoints have at least two distinct primes. Cancelling
the odd prime of the centre puts all four primes into a single
number of the form 2^k - 1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

private theorem fresh_ne {a b : ℕ} (h : 1 < b) (ho : ¬2 ∣ b)
    (proj : a = oddRad b) : a ≠ 1 := by
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h.ne'
  have mem : p ∈ b.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by rintro rfl;exact ho dv,Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩⟩
  have d : p ∣ oddRad b := Finset.dvd_prod_of_mem _ mem
  exact fun eq => hp.ne_one (Nat.dvd_one.mp (by rwa [←proj,eq] at d))

theorem four_endpoint_primes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (odd : x%2 = 1) :
    4 ≤ ((x.gcd y)*((x+2).gcd (y+2))).primeFactors.card := by
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have six := gap_six hx same
  have ⟨l,r⟩ := project lt a.symm.subset c.symm.subset
  have first : 2 ≤ x.primeFactors.card := by
    by_contra! small
    have e := single_prime_fresh (i:=0) hx lt a b (by decide) (by simpa using small)
    exact fresh_ne (by omega) (by omega) l (by simp [e])
  have last : 2 ≤ (x+2).primeFactors.card := by
    by_contra! small
    have e := single_prime_fresh (x:=x+1) (i:=1) (by omega) (by omega) b c (by decide)
      (by simpa using small)
    exact fresh_ne (by omega) (by omega) r (by simp [e])
  have cp : x.Coprime (x+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd))
  rw [Nat.primeFactors_mul (Nat.gcd_pos_of_pos_left _ hx).ne'
    (Nat.gcd_pos_of_pos_left _ (by omega)).ne',Nat.primeFactors_gcd hx.ne' (hx.trans lt).ne',
    Nat.primeFactors_gcd (by omega) (by omega),←a,←c,Finset.inter_self,Finset.inter_self,
    Finset.card_union_of_disjoint cp.disjoint_primeFactors]
  omega

theorem even_centre {x y p : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ne : p ≠ 2) (supp : (x+1).primeFactors = {p,2}) :
    let X := x+1
    let Y := y+1
    let k := phase X Y p * minor X Y p 2
    x.gcd y * (x+2).gcd (y+2) ∣ 2^k-1 ∧
      4 ≤ (2^k-1 : ℕ).primeFactors.card ∧ 12 ≤ k := by
  intro X Y k
  have odd : x%2 = 1 := by
    have := Nat.dvd_of_mem_primeFactors (show 2 ∈ (x+1).primeFactors by rw [supp];simp)
    omega
  have cp : x.Coprime (x+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd))
  obtain ⟨pos,l,r⟩ := centre_minor hx lt same ne supp
  have div : x.gcd y * (x+2).gcd (y+2) ∣ 2^k-1 := by
    apply (Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) cp).mul_dvd_of_dvd_of_dvd
    all_goals
      unfold k X Y phase
      split
      · rename_i h
        rw [one_mul]
        rwa [ite_eq_left h] at r
      · rename_i h
        rw [ite_eq_right h] at r
        rw [mul_comm 2, pow_mul, ←one_pow 2 (M:=ℕ), Nat.sq_sub_sq]
        first | exact dvd_mul_of_dvd_right l _ | exact dvd_mul_of_dvd_left r _
  have kp : 0 < k := Nat.mul_pos (phase_pos _ _ _) pos
  have h : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) kp.ne'
  have card := (four_endpoint_primes hx lt same odd).trans
    (Finset.card_le_card (Nat.primeFactors_mono div (by omega)))
  refine ⟨div,card,?_⟩
  by_contra! small
  have table : ∀ i : Fin 12, (2^i.val-1 : ℕ).primeFactors.card < 4 := by decide +kernel
  exact (table ⟨k,small⟩).not_ge card

#print axioms four_endpoint_primes
#print axioms even_centre
end ErdosWoods.Three.Benelux.Shared
