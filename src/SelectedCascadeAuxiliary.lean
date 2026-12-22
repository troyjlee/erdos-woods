import SelectedPlaces
import SelectedCascadeBlock

/-!
# Auxiliary denominators with a uniform bound at each prime

A fixed set of distinct auxiliary primes can fund any given
exponential precision. The allowed discrepancy at each individual
place may be arbitrarily small.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open Selected Filter

def denom (P : Finset ℕ) (m : ℕ → ℕ) := ∏ p ∈ P, p ^ m p

theorem denom_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (m : ℕ → ℕ) :
    0 < denom P m := prod_pos fun p h => pow_pos (hp p h).pos _

theorem denom_log {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (m : ℕ → ℕ) :
    log (denom P m) = ∑ p ∈ P, m p * log p := by
  simp only [denom,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod (s:=P) (f:=fun p => (p:ℝ)^m p) (fun p h => pow_ne_zero _
    (by exact_mod_cast (hp p h).ne_zero : (p:ℝ) ≠ 0))]
  simp only [log_pow]

variable {K : Type} [Field K] [NumberField K]

theorem denom_local {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (m : ℕ → ℕ) (v : FinPlace K) :
    v.abv (denom P m:K) =
      if v.resPrime.val ∈ P then ((v.resPrime.val:ℝ)⁻¹)^m v.resPrime.val else 1 := by
  have h (p : ℕ) (h : p ∈ P) (hn : p ≠ v.resPrime.val) : v.abv (p:K) = 1 :=
    nat_unit v (fun hd => hn ((Nat.prime_dvd_prime_iff_eq v.resPrime.property (hp p h)).mp hd).symm)
  simp only [denom,Nat.cast_prod,Nat.cast_pow,map_prod,map_pow]
  split
  next he =>
    rw [prod_eq_single_of_mem v.resPrime.val he (fun p h₁ h₂ => by simp [h _ h₁ h₂]),
      v.abv_resPrime]
  next he =>
    refine prod_eq_one fun p h₁ => ?_
    rw [h _ h₁ (by rintro rfl; contradiction),one_pow]

theorem denom_weight (K : Type) [Field K] [NumberField K]
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (m : ℕ → ℕ) :
    (∑ v ∈ points K P, v.place.weight * log (v.abv (denom P m:K))) =
      -log (denom P m) := by
  rw [denom_log hp,← sum_neg_distrib,
    ← weight_sum K hp (fun p => -(m p * log p))]
  refine sum_congr rfl fun v hv => ?_
  rw [denom_local hp,ite_eq_left (mem_points.mp hv),log_pow,log_inv,mul_neg]


theorem auxiliary (V : Finset (FinPlace K)) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset (FinPlace K), Disjoint V S ∧
       ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, 0 < N ∧ n*B ≤ log N ∧
        (∀ v ∈ V, v.abv (N:K) = 1) ∧ (∀ v ∈ S, -(n:ℝ)*δ ≤ log (v.abv (N:K))) ∧
        (∑ v ∈ S, v.place.weight * log (v.abv (N:K))) = -log N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B/δ)
  let Q := V.image fun v => v.resPrime.val
  obtain ⟨P,hPQ,hk'⟩ := (Nat.infinite_setOfPred_prime.sdiff Q.finite_toSet).exists_subset_card_eq k
  have hp (p) (h : p ∈ P) : Nat.Prime p := (hPQ h).1
  have hout (v) (h : v ∈ V) : v.resPrime.val ∉ P :=
    fun e => (hPQ e).2 (mem_image_of_mem _ h)
  refine ⟨points K P, disjoint_left.mpr (fun v h e => hout v h (mem_points.mp e)),?_⟩
  have h0 (p) (h : p ∈ P) : 0 < log p :=
    log_pos (by exact_mod_cast (hp p h).one_lt)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, 2*log p/δ ≤ n :=
    (P.eventually_all).mpr fun p _ => tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop _)
  filter_upwards [ev] with n hn
  let m (p : ℕ) := ⌊n*δ/log p⌋₊
  refine ⟨denom P m,denom_pos hp m,?_,?_,?_,denom_weight K hp m⟩
  · rw [denom_log hp]
    calc
      _ ≤ ∑ _p ∈ P, n*δ/2 := by
        rw [sum_const,nsmul_eq_mul,hk']
        nlinarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hk).le (Nat.cast_nonneg (α:=ℝ) n)]
      _ ≤ _ := sum_le_sum fun p h => by
        have hw := (div_lt_iff₀ (h0 p h)).mp (Nat.lt_floor_add_one (n*δ/log p))
        change n*δ < ((m p:ℝ)+1)*log p at hw
        nlinarith [(div_le_iff₀ hd).mp (hn p h)]
  · exact fun v h => (denom_local hp m v).trans (ite_eq_right (hout v h))
  · intro v h
    have hh := mem_points.mp h
    rw [denom_local hp,ite_eq_left hh,log_pow,log_inv,mul_neg,neg_mul]
    exact neg_le_neg ((le_div_iff₀ (h0 _ hh)).mp (Nat.floor_le (by positivity)))

/-- One fixed multiplier makes a correction uniformly small at all original places. -/
theorem multiplier (V : Finset (FinPlace K)) (B : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ v ∈ V, log (v.abv (M:K)) ≤ -B := by
  let Q := V.image fun v => v.resPrime.val
  have hp (p) (h : p ∈ Q) : Nat.Prime p := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact v.resPrime.property
  obtain ⟨k,hk⟩ := exists_nat_gt (B/log 2)
  refine ⟨denom Q (fun _ => k),denom_pos hp _,fun v h => ?_⟩
  rw [denom_local hp,ite_eq_left (mem_image_of_mem _ h),log_pow,log_inv,mul_neg]
  apply neg_le_neg
  exact ((div_lt_iff₀ (log_pos (by norm_num))).mp hk).le.trans
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by
      exact_mod_cast v.resPrime.property.two_le)) (by positivity))

end ErdosWoods.Comparison.Orders.Cascade
