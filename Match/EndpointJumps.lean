import Match.EndpointEight
import Match.EndpointNine
import Match.EndpointEleven
import Three.BeneluxEndpointSeven

/-!
# Distinct prime witnesses at the two endpoints

The argument gives a separate valuation increase at each endpoint of
an all-dividing match. Its strength depends only on the smaller centre X.
The two witnesses cannot coincide because their squares divide two
integers at distance two.
-/

set_option autoImplicit false
set_option exponentiation.threshold 23000
set_option maxHeartbeats 1000000

namespace ErdosWoods.Three
open Benelux.Shared

def endpointExponent (X : ℕ) : ℕ :=
  if 2^22000 ≤ X then 11 else
  if 2^905 ≤ X then 10 else
  if 2^394 ≤ X then 9 else
  if 2^128 ≤ X then 8 else 7

theorem endpoint_caps {x y : ℕ} (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    (¬ y ∣ x ^ endpointExponent (x+1)) ∧
    (¬ y+2 ∣ (x+2) ^ endpointExponent (x+1)) := by
  unfold endpointExponent
  split
  · exact endpoint_eleven lt same div (by assumption)
  split
  · exact endpoint_ten lt same div (by assumption)
  split
  · exact endpoint_nine lt same div (by assumption)
  split
  · exact endpoint_eight lt same div (by assumption)
  · exact endpoint_seven lt same div

private theorem jump_square {x y p n : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : p.Prime)
    (d : p ∣ x) (hn : 1 ≤ n) (jump : n*x.factorization p < y.factorization p) :
    p^2 ∣ y := by
  apply (hp.pow_dvd_iff_le_factorization hy.ne').mpr
  have h := Nat.mul_le_mul hn ((hp.dvd_iff_one_le_factorization hx.ne').mp d)
  omega

theorem endpoint_jumps {x y : ℕ} (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x+2 ∧
      endpointExponent (x+1) * x.factorization p < y.factorization p ∧
      endpointExponent (x+1) * (x+2).factorization q < (y+2).factorization q := by
  have hx : 0 < x := by
    have l : x ∣ y := div 0 (by decide)
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  obtain ⟨l,r⟩ := endpoint_caps lt same div
  obtain ⟨p,hp,dp,jp⟩ := high_factor hx (by omega) (same 0 (by decide)) l
  obtain ⟨q,hq,dq,jq⟩ := high_factor (by omega) (by omega) (same 2 (by decide)) r
  refine ⟨p,q,hp,hq,?_,dp,dq,jp,jq⟩
  rintro rfl
  have level : 1 ≤ endpointExponent (x+1) := by
    unfold endpointExponent
    split_ifs <;> decide
  have a := jump_square hx (by omega) hp dp level jp
  have b := jump_square (by omega) (by omega) hp dq level jq
  have bound := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right a).mpr b)
  nlinarith [hp.two_le]

#print axioms endpoint_jumps
end ErdosWoods.Three
