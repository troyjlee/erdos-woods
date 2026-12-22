import SpectralCorrelation

/-!
# Summing the common trace over prime powers

A finite prime set may include arbitrary extra primes. Powers
past the profile endpoint cost zero. Every remaining nonzero
von Mangoldt coefficient occurs exactly once.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Finset Real
open scoped ArithmeticFunction.vonMangoldt Classical
variable {H N d J : ℕ} {B : Finset ℕ}

def localContact (H N J p : ℕ) :=
  log p * ∑ e ∈ range J, pair H N (p^(e+1))

def Covers (B : Finset ℕ) (H N : ℕ) :=
  (∀ p ∈ B, Nat.Prime p) ∧ ∀ p, Nat.Prime p → p ≤ H*N → p ∈ B

theorem pair_zero (hd : H*N < d) : pair H N d = 0 := by
  unfold pair rows
  refine sum_eq_zero fun n hn => ?_
  have h : n+1 < d := lt_of_le_of_lt (mem_range.mp hn) hd
  simp only [Nat.div_eq_of_lt h,carry_zero,mul_zero,zero_mul]

theorem mangoldt_pair (H N : ℕ) :
    ∑ d ∈ range (H*N+1), Λ d * pair H N d = contact H N := by
  simp only [pair,contact,rows,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← price_eq (M:=H*N) (mem_range.mp hi) H,mul_sum,sum_mul]
  exact sum_congr rfl fun d _ => by ring

theorem local_sum (hB : Covers B H N) (hJ : H*N < 2^J) :
    ∑ p ∈ B, localContact H N J p = contact H N := by
  let S := B ×ˢ range J
  let f (a : ℕ × ℕ) := a.1 ^ (a.2+1)
  let W := S.image f
  let R := range (H*N+1)
  let term (d : ℕ) := Λ d * pair H N d
  have inj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨p,k⟩ ha ⟨q,m⟩ hb h
    have hp := hB.1 p (mem_product.mp ha).1
    have hq := hB.1 q (mem_product.mp hb).1
    change p^(k+1) = q^(m+1) at h
    have hdiv : p ∣ q^(m+1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero k)
    have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv)
    subst q
    have he := pow_right_injective₀ hp.pos hp.ne_one h
    exact Prod.ext rfl (Nat.succ.inj he)
  have off (d : ℕ) (hd : d ∉ R) : term d = 0 := by
    have hh : H*N < d := Nat.lt_of_not_ge fun he => hd (mem_range.mpr (Nat.lt_succ_of_le he))
    simp only [term,pair_zero hh,mul_zero]
  have on (d : ℕ) (hd : d ∉ W) : term d = 0 := by
    by_cases h : d ∈ R
    · have hm : d ≤ H*N := Nat.le_of_lt_succ (mem_range.mp h)
      suffices Λ d = 0 by simp only [term,this,zero_mul]
      by_contra ne
      obtain ⟨p,k,hp,hk,rfl⟩ :=
        (isPrimePow_nat_iff d).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ne)
      have hpB := hB.2 p hp ((le_self_pow₀ hp.one_le hk.ne').trans hm)
      have hkJ : k < J := by
        by_contra! hh
        exact hJ.not_ge (((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
          (Nat.pow_le_pow_left hp.two_le k)).trans hm)
      exact hd (mem_image.mpr ⟨(p,k-1),mem_product.mpr ⟨hpB,mem_range.mpr (by omega)⟩,
        by simp only [f,Nat.sub_add_cancel hk]⟩)
    exact off d h
  have he : ∑ d ∈ W, term d = ∑ d ∈ R, term d :=
    (sum_subset (subset_union_left (s₁:=W) (s₂:=R)) (fun d _ => on d)).trans
      (sum_subset subset_union_right (fun d _ => off d)).symm
  rw [← mangoldt_pair,← he]
  rw [show W = (B ×ˢ range J).image f from rfl,sum_image inj,sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [localContact,mul_sum]
  exact sum_congr rfl fun e _ => by
    simp only [term,f,ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime (hB.1 p hp)]

#print axioms local_sum
end ErdosWoods.Comparison.Orders.Trace
