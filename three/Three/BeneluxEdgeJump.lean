import Three.BeneluxDescentParity
import Three.BeneluxMixedFourth

/-!
# Exact multiplicities at the compressed exterior difference

Every prime whose valuation more than triples at the centre appears to
exactly twice its old valuation in the compressed difference. If the other
column divides, the fourth-power classification supplies such a prime
unless the reduced gap is one. Either orientation is allowed.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem Centre.jump {x y L W E p : ℕ} (c : Centre x y L W E)
    (hx : 0 < x) (lt : x < y) (ne : W ≠ E)
    (up : 3*x.factorization p < y.factorization p) :
    (spread W E).factorization p = 2*x.factorization p := by
  have yg := high_mul x y
  have gp := Nat.gcd_pos_of_pos_left y hx
  have hp := Nat.pos_of_mul_pos_left (yg.symm ▸ (hx.trans lt) : 0 < x.gcd y * high x y)
  have eq := congrArg (fun n : ℕ => n.factorization p) yg
  have comp := congrArg (fun n : ℕ => n.factorization p) (c.compression hx)
  have sp : 0 < spread W E := by unfold spread; omega
  simp only [Nat.factorization_mul gp.ne' hp.ne', Finsupp.add_apply,
    Nat.factorization_gcd hx.ne' (hx.trans lt).ne', Finsupp.inf_apply] at eq
  simp only [Nat.factorization_gcd hp.ne' (show (x.gcd y)^2 ≠ 0 by positivity),
    Nat.factorization_gcd hp.ne' sp.ne',Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.factorization_gcd hx.ne' (hx.trans lt).ne',Finsupp.inf_apply] at comp
  omega

/-- A prime that grows by a factor exceeding four has strictly positive
even valuation in the compressed difference, equal to twice the initial one. -/
def Jump (x y d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ 4*x.factorization p < y.factorization p ∧
    d.factorization p = 2*x.factorization p

theorem Centre.fourth {x y L W E : ℕ} (c : Centre x y L W E)
    (hx : 0 < x) (lt : x < y) (same : x.primeFactors = y.primeFactors)
    (cap : ¬y ∣ x^4) : Jump x y (spread W E) := by
  have ne := c.ne (fun h => cap (by rw [←h];exact pow_dvd_pow _ (by decide)))
  have ex : ∃ p ∈ y.primeFactors, 4*x.factorization p < y.factorization p := by
    by_contra! all
    apply cap
    rw [←Nat.factorization_le_iff_dvd (hx.trans lt).ne' (Nat.pow_pos hx).ne',
      Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply,smul_eq_mul]
    by_cases h : p ∈ y.primeFactors
    · exact all p h
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
    rw [h]
    exact Nat.zero_le _
  obtain ⟨p,h,up⟩ := ex
  exact ⟨p,Nat.prime_of_mem_primeFactors h,
    Nat.dvd_of_mem_primeFactors (same.symm.subset h),up,c.jump hx lt ne (by omega)⟩

private theorem square_unit {a b : ℕ} (ha : 0 < a) (sq : b+1=(a+1)^2) :
    gap a b = 1 := by
  have l : b=a*(a+2) := by nlinarith only [sq]
  have r : a+1 ∣ b+1 := by rw [sq];exact dvd_pow_self _ (by decide)
  have v := gap_mul a b
  rw [Nat.gcd_eq_left (show a ∣ b from ⟨_,l⟩),Nat.gcd_eq_left r] at v
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha (Nat.succ_pos a))
  rw [v, mul_one]
  apply Nat.sub_eq_of_eq_add
  rw [l, Nat.succ_eq_add_one]; ring

theorem upper_jump {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (nontriv : 1 < gap a b) :
    Jump (a+1) (b+1) (spread (base a b * upperLow a b) (gap a b / upperG a b)) := by
  apply (upper_centre lt).fourth (by omega) (by omega) right
  intro cap
  exact nontriv.ne' (square_unit ha (Mixed.fourth ha lt left right (.inl ⟨l,cap⟩)).1)

theorem lower_jump {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (r : a+1 ∣ b+1) (nontriv : 1 < gap a b) :
    Jump a b (spread (base a b * lowerLow a b) (gap a b / lowerG a b)) := by
  apply (lower_centre ha lt).fourth (by omega) lt left
  intro cap
  have ap : 0 < a := by omega
  exact nontriv.ne' (square_unit ap (Mixed.fourth ap lt left right (.inr ⟨r,cap⟩)).1)

#print axioms Centre.jump
#print axioms upper_jump
#print axioms lower_jump
end ErdosWoods.Three.Benelux.Descent
