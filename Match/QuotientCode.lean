import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Encoding a quotient by a root and its exponent remainders

Take m = r+2. Every prime of V divides N, and every prime occurring
at least twice in V has its square dividing N. Collect the primes
by their exponent modulo m. The classes numbered 2 and higher can
each be charged a square against N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three.QuotientCode
open Finset

def root (r V : ℕ) := ∏ p ∈ V.primeFactors, p^(V.factorization p/(r+2))

def piece (r V j : ℕ) := ∏ p ∈ V.primeFactors,
  if V.factorization p%(r+2)=j then p else 1

def weight (r V : ℕ) := piece r V 1 * ∏ i ∈ range r, piece r V (i+2)^2

variable {N V r : ℕ}

private theorem collect (r V : ℕ) (w : ℕ → ℕ) :
    (∏ i ∈ range r, piece r V (i+2)^(w i)) =
    ∏ p ∈ V.primeFactors, if 2≤V.factorization p%(r+2) then
      p^(w (V.factorization p%(r+2)-2)) else 1 := by
  simp only [piece,←prod_pow]
  rw [prod_comm]
  refine prod_congr rfl fun p _ => ?_
  let j := V.factorization p%(r+2)
  have jl : j<r+2 := Nat.mod_lt _ (by omega)
  by_cases h : 2≤j
  · have hi : j-2∈range r := mem_range.mpr (by omega)
    rw [ite_eq_left h]
    calc
      _ = ∏ i ∈ range r, if i=j-2 then p^(w i) else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases e : i=j-2
        · rw [ite_eq_left e,ite_eq_left (show V.factorization p%(r+2)=i+2 by change j=i+2;omega)]
        rw [ite_eq_right e,ite_eq_right (show V.factorization p%(r+2)≠i+2 by change j≠i+2;omega),
          one_pow]
      _ = _ := by rw [prod_ite_eq',ite_eq_left hi]
  rw [ite_eq_right h]
  exact prod_eq_one fun i _ => by
    rw [ite_eq_right (show V.factorization p%(r+2)≠i+2 by change j≠i+2;omega),one_pow]

theorem rebuild (r : ℕ) (vp : 0<V) :
    root r V^(r+2) * piece r V 1 * (∏ i ∈ range r, piece r V (i+2)^(i+2)) = V := by
  rw [collect r V (fun i => i+2),root,←prod_pow,piece,←prod_mul_distrib,←prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self vp.ne')
  change (∏ p ∈ V.primeFactors, _) = ∏ p ∈ V.primeFactors, p^(V.factorization p)
  refine prod_congr rfl fun p _ => ?_
  let e := V.factorization p
  let j := e%(r+2)
  have split : e/(r+2)*(r+2)+j=e := by
    rw [Nat.mul_comm,Nat.add_comm];exact Nat.mod_add_div _ _
  rw [←pow_mul]
  by_cases h : 2≤j
  · rw [ite_eq_left h,ite_eq_right (show V.factorization p%(r+2)≠1 by change j≠1;omega),mul_one,
      ←pow_add,Nat.sub_add_cancel h,split]
  rw [ite_eq_right h,mul_one]
  by_cases eq : j=1
  · rw [ite_eq_left eq,←pow_succ,←eq,split]
  rw [ite_eq_right eq,mul_one,show e/(r+2)*(r+2)=e by omega]

theorem root_le (r : ℕ) (vp : 0<V) : root r V^(r+2)≤V := by
  have d : root r V^(r+2)∣V := (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans
    (dvd_of_eq (rebuild r vp))
  exact Nat.le_of_dvd vp d

theorem weight_pos (r V : ℕ) : 0<weight r V := by
  have pp (j : ℕ) : 0<piece r V j := by
    apply Nat.pos_of_ne_zero
    refine prod_ne_zero_iff.mpr (fun p hp => ?_)
    split
    · exact (Nat.prime_of_mem_primeFactors hp).ne_zero
    · decide
  exact Nat.mul_pos (pp _) (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (pp _).ne')))

theorem weight_dvd (r : ℕ) (np : 0<N)
    (support : ∀ p : ℕ, p.Prime → p∣V → p∣N ∧ (p^2∣V → p^2∣N)) :
    weight r V ∣ N := by
  rw [weight,collect r V (fun _ => 2),piece,←prod_mul_distrib]
  have sub : V.primeFactors ⊆ N.primeFactors := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact pr.mem_primeFactors (support p pr (Nat.dvd_of_mem_primeFactors hp)).1 np.ne'
  have full : (∏ p ∈ V.primeFactors, p^(N.factorization p))∣N := by
    apply dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p^(N.factorization p)) sub)
    exact dvd_of_eq (Nat.prod_factorization_pow_eq_self np.ne')
  apply dvd_trans _ full
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨one,two⟩ := support p pr d
  have low := pr.factorization_pos_of_dvd np.ne' one
  by_cases h : 2≤V.factorization p%(r+2)
  · have e := h.trans (Nat.mod_le (V.factorization p) (r+2))
    have l := (pr.pow_dvd_iff_le_factorization np.ne').mp
      (two ((pr.pow_dvd_iff_le_factorization nz).mpr e))
    rw [ite_eq_left h,ite_eq_right (by omega : V.factorization p%(r+2)≠1),one_mul]
    exact Nat.pow_dvd_pow _ l
  rw [ite_eq_right h,mul_one]
  split
  · exact dvd_pow_self _ low.ne'
  · exact one_dvd _

#print axioms rebuild
#print axioms weight_dvd
end ErdosWoods.Three.QuotientCode
