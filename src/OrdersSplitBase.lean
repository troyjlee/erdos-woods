import OrdersFree
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# Many split primes of polynomial size

Use n terms of a translated progression through a fixed integral
primitive element. With εn forbidden rational primes there is a free
Galois orbit over an allowed prime at most n^(4[E:ℚ]).
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

open Finset

namespace Progression
variable (v : FinPlace K) {n j i : ℕ}


def cloud (z : 𝓞 K) (n i : ℕ) : 𝓞 K := ((2*n^3+i:ℕ):𝓞 K) - z

omit [NumberField K] in
theorem shift (z : 𝓞 K) (i j : ℕ) :
    (cloud z n i : K) - (cloud z n j : K) = (1:ℕ) * ((i:K)-j) := by
  simp [cloud]

theorem bounded {z : 𝓞 K} (hn : 4 ≤ n) (hz : house (z:K) ≤ n) (hi : i < n)
    (σ : K →+* ℂ) :
    (n:ℝ)^3 ≤ ‖σ (cloud z n i : K)‖ ∧ ‖σ (cloud z n i : K)‖ ≤ (n:ℝ)^4 := by
  let a := 2*n^3+i
  have h : σ (cloud z n i : K) = (a:ℂ) - σ z := by
    change σ (((a:𝓞 K)-z:𝓞 K):K) = _
    simp
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have h₀ : ‖σ z‖ ≤ (n:ℝ) := (norm_embedding_le_house _ σ).trans hz
  have h₁ : (n:ℝ) ≤ (n:ℝ)^3 :=
    le_self_pow₀ (by linarith only [hr]) (by decide)
  have h₂ : (4:ℝ)*n^3 ≤ n^4 := by
    rw [pow_succ _ 3,mul_comm]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have he : ‖(a:ℂ)‖ = 2*(n:ℝ)^3+i := by rw [Complex.norm_natCast]; simp [a]
  rw [h]
  exact ⟨le_trans (by linarith only [h₀,h₁,he,Nat.cast_nonneg (α:=ℝ) i])
      (norm_sub_norm_le _ _),
    le_trans (norm_sub_le _ _) (by linarith only [h₀,h₁,h₂,he,hr'])⟩

theorem under_prime {x : 𝓞 K} (hx : x ≠ 0)
    (hu : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (n:ℝ)^4)
    (hv : x ∈ v.asIdeal) : v.resPrime.val ≤ n^(4*finrank ℚ K) := by
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have h₀ : v.resPrime.val ≤ Ideal.absNorm v.asIdeal := by
    rw [v.absNorm_eq]
    exact Nat.le_self_pow v.f_pos.ne' _
  have h₁ : (Ideal.absNorm v.asIdeal:ℝ) ≤ |(Algebra.norm ℤ x:ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn) (by
      simpa only [Int.natCast_natAbs] using Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hv))
  have h₂ : |(Algebra.norm ℤ x:ℝ)| ≤ ((n:ℝ)^4)^finrank ℚ K := by
    have he : |(Algebra.norm ℤ x:ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x:K))‖ := by
      rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast]
    rw [he,Algebra.norm_eq_prod_embeddings,norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun σ _ => hu σ.toRingHom)).trans_eq ?_
    rw [prod_const,card_univ,AlgHom.card]
  refine h₀.trans ?_
  rw [pow_mul]
  exact_mod_cast h₁.trans h₂

def over (K : Type) [Field K] [NumberField K] (S : Finset ℕ) :=
  (S.filter Nat.Prime).biUnion (pPlaces K)

theorem over_mem {S : Finset ℕ} : v ∈ over K S ↔ v.resPrime.val ∈ S := by
  simp [over,v.resPrime.property]

theorem over_card (K : Type) [Field K] [NumberField K] (S : Finset ℕ) :
    (over K S).card ≤ (finrank ℚ K) * S.card := by
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => finrank ℚ K) ?_).trans ?_)
  · intro a ha
    have : Fact a.Prime := ⟨(mem_filter.mp ha).2⟩
    exact card_pPlaces_le K a
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_filter_le ..)

#print axioms under_prime
end Progression
end ErdosWoods.Comparison.Orders.Tree
