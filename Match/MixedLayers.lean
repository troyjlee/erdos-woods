import Match.RepeatedCofactorSmall

/-! # Two-layer products for mixed centre quotients

A prime of type (1,2) occurs only once in the quotient. Every other
prime of exponent one in the smaller centre which also occurs in the
quotient contributes its square to the shifted gap multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Finset Real
open ConcentratedSupport

/-- Product of primes of prescribed multiplicities in two numbers. -/
def matchedLayer (X Y a b : ℕ) : ℕ :=
  ∏ p ∈ X.primeFactors with X.factorization p=a ∧ Y.factorization p=b, p

namespace Mixed
variable {X Y a b p V W j x y s : ℕ}

theorem pos (X Y a b : ℕ) : 0<matchedLayer X Y a b :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem log_layer (X Y a b : ℕ) :
    log (matchedLayer X Y a b) =
    ∑ p∈X.primeFactors, if X.factorization p=a ∧ Y.factorization p=b then log p else 0 := by
  unfold matchedLayer
  rw [Nat.cast_prod, log_prod (by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero),sum_filter]

theorem layer_hit (ne : matchedLayer X Y a b ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ X.factorization r=a ∧ Y.factorization r=b := by
  by_contra! h
  refine ne (prod_eq_one ?_)
  intro r hr
  obtain ⟨hit,e,f⟩ := mem_filter.mp hr
  exact False.elim ((h r (Nat.prime_of_mem_primeFactors hit) e) f)

/-- All the (1,2)-primes divide the cofactor when one repeated
prime power is removed from the quotient. -/
theorem cofactor (xp : 0<X) (yp : 0<Y) (hp : p.Prime) (jump : 2≤j)
    (v : Y=X*(p^j*W)) :
    matchedLayer X Y 1 2 ∣ singlePart W := by
  have wp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (v ▸ yp : 0<X*(p^j*W)))
  let U := X.primeFactors.filter (fun r => X.factorization r=1 ∧ Y.factorization r=2)
  have sub : U ⊆ W.primeFactors.filter (fun r => W.factorization r=1) := by
    intro r hr
    obtain ⟨hit,e,f⟩ := mem_filter.mp hr
    have pr := Nat.prime_of_mem_primeFactors hit
    rw [v,Nat.factorization_mul xp.ne' (mul_ne_zero (pow_ne_zero _ hp.ne_zero) wp.ne'),Finsupp.add_apply,e,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) wp.ne',Finsupp.add_apply,
      hp.factorization_pow] at f
    have ne : r≠p := by
      intro eq
      rw [eq,Finsupp.single_eq_same] at f
      omega
    rw [Finsupp.single_eq_of_ne ne] at f
    have one : W.factorization r=1 := by omega
    exact mem_filter.mpr ⟨pr.mem_primeFactors (Nat.dvd_of_factorization_pos
      (by omega : W.factorization r≠0)) wp.ne',one⟩
  exact prod_dvd_prod_of_subset _ _ id sub

/-- The primes lost to (1,2) share a single budget with the
squares of all the prime powers selected at a tenfold jump. -/
theorem gap_dvd (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    highPart (x+1) (y+1)^2 * matchedLayer (x+1) (y+1) 1 2 ∣ s-2 := by
  obtain ⟨t,lo,gt,pay,_⟩ := high_data lt same div
  have hx := (gap_floor lt same div gap).1
  have eq := Nat.eq_of_mul_eq_mul_left (show 0<x*(x+1)*(x+2) by positivity) (gt.symm.trans gap)
  subst t
  obtain ⟨V,v⟩ := div 1 (by decide)
  obtain ⟨z,ez⟩ := pay
  refine ⟨z / matchedLayer (x+1) (y+1) 1 2,?_⟩
  have zp : 0<z := Nat.pos_of_mul_pos_left (by rw [←ez];omega)
  have sub : ((x+1).primeFactors.filter (fun r => (x+1).factorization r=1 ∧
      (y+1).factorization r=2)) ⊆ z.primeFactors := by
    intro r hr
    obtain ⟨hit,e,f⟩ := mem_filter.mp hr
    obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hit
    have d := quotient_hit (by omega) (by omega) v e (by omega)
    have dg : r∣s-2 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
      rw [Excess.form lt v (by omega) gap]
      exact dvd_mul_of_dvd_right (dvd_pow dr (by decide : 2≠0)) _
    rw [ez] at dg
    apply pr.mem_primeFactors _ zp.ne'
    refine (pr.dvd_mul.mp dg).resolve_left ?_
    intro dp
    have := ((highPart_prime_iff (by omega) pr).mp (pr.dvd_of_dvd_pow dp)).2
    omega
  have dz : matchedLayer (x+1) (y+1) 1 2 ∣ z :=
    (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  rw [mul_assoc,Nat.mul_div_cancel' dz,←ez]

end Mixed
end ErdosWoods.Three
