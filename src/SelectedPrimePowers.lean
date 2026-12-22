import Mathlib.NumberTheory.Chebyshev
import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators

/-!
# Passing from a Mangoldt sum to the logarithmic mass of denominator primes

The upper endpoint is included and the lower one excluded, as in
`mem_denominators`. We remove all proper prime powers in one residue
class by the error estimate for the unrestricted Chebyshev functions.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open Real Filter Finset
open scoped Topology

variable (a : ℕ)

private def mangoldt (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if n % 12 = a then vonMangoldt n else 0

private def primeLog (x : ℝ) : ℝ :=
  ∑ p ∈ PrimeEstimate.primes (log x) with p.val % 12 = a, log p.val

private theorem primeLog_eq {x : ℝ} (hx : 0 < x) :
    primeLog a x =
      ∑ n ∈ (range (⌊x⌋₊+1)).filter (fun n => n % 12 = a) with n.Prime, vonMangoldt n := by
  refine sum_bij' (fun p _ => p.val)
    (fun n hn => (⟨n,(mem_filter.mp hn).2⟩ : Nat.Primes)) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  · intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    rw [PrimeEstimate.mem_primes,log_le_log_iff (prime_pos _) hx] at hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_floor_iff hx.le).mpr hp)),ha⟩,p.property⟩
  · intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨PrimeEstimate.mem_primes.mpr ?_,ha⟩
    exact (log_le_log_iff (by exact_mod_cast hp.pos) hx).mpr
      ((Nat.le_floor_iff hx.le).mp (Nat.le_of_lt_succ (mem_range.mp hn)))
  · exact fun p _ => (vonMangoldt_apply_prime p.property).symm

private theorem error {x : ℝ} (hx : 0 < x) :
    0 ≤ mangoldt a (⌊x⌋₊+1) - primeLog a x ∧
    mangoldt a (⌊x⌋₊+1) - primeLog a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [mangoldt, ← sum_filter, primeLog_eq a hx, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    ← sum_filter_add_sum_filter_not _ Nat.Prime _, add_sub_cancel_left]
  refine ⟨sum_nonneg (fun _ _ => vonMangoldt_nonneg),?_⟩
  rw [sum_subset (s₁ := {n ∈ Ioc 0 ⌊x⌋₊ | ¬ n.Prime})
    (s₂ := {n ∈ range (⌊x⌋₊+1) | ¬ n.Prime}) ?_ ?_]
  · exact sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (mem_Ioc.mp (mem_filter.mp hn).1).2),(mem_filter.mp hn).2⟩
  · intro n hn hn'
    simp only [mem_filter,mem_Ioc,mem_range] at hn hn'
    have : n = 0 := Nat.eq_zero_of_not_pos (fun h => hn' ⟨⟨h,Nat.le_of_lt_succ hn.1⟩,hn.2⟩)
    simp [this]

private theorem error_limit :
    Tendsto (fun x : ℝ => (mangoldt a (⌊x⌋₊+1) - primeLog a x) / x) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine squeeze_zero' ?_ ?_ (tendsto_sqrt_atTop.const_div_atTop C)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (error a hx).1 hx.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_le_div_iff₀ hx (sqrt_pos.mpr hx)]
    refine (mul_le_mul_of_nonneg_right ((error a hx).2.trans (hC x)) (sqrt_nonneg x)).trans_eq ?_
    rw [mul_assoc,Real.mul_self_sqrt hx.le]

/-- Passage from the asymptotic with von Mangoldt weights to denominator bands. -/
theorem denLog_mod_twelve_of_mangoldt (h : Tendsto
    (fun N : ℕ => (∑ n ∈ range N, if n % 12 = a then vonMangoldt n else 0) / N)
    atTop (𝓝 (1/4 : ℝ))) (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => (∑ p ∈ (denominators I (logBand hg t)).filter
      (fun p => p.val % 12 = a), log p.val) / exp t) atTop
      (𝓝 ((1 / I.lo - exp g / I.hi) / 4)) := by
  have hN : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_nat_floor_atTop
  have hr : Tendsto (fun x : ℝ => ((⌊x⌋₊ + 1 : ℕ):ℝ) / x) atTop (𝓝 1) := by
    simp only [Nat.cast_add,Nat.cast_one,add_div]
    simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).add
      (tendsto_id (x := atTop (α := ℝ)) |>.const_div_atTop 1)
  have ht : Tendsto (fun x => primeLog a x / x) atTop (𝓝 (1 / 4)) := by
    have hh := ((h.comp hN).mul hr).sub (error_limit a)
    rw [mul_one,sub_zero] at hh
    refine hh.congr' (.of_forall fun x => ?_)
    dsimp only [Function.comp_apply,mangoldt]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity), sub_div]
    ring
  have scale {c : ℝ} (hc : 0 < c) : Tendsto (fun t => primeLog a (c * exp t) / exp t)
      atTop (𝓝 (c/4)) := by
    have hh := (ht.comp (Tendsto.const_mul_atTop hc tendsto_exp_atTop)).mul_const c
    rw [one_div_mul_eq_div] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    simp only [Function.comp_apply]
    field_simp
  rw [sub_div]
  refine ((scale (one_div_pos.mpr I.pos)).sub
    (scale (div_pos (exp_pos g) I.hi_pos))).congr' (.of_forall fun t => ?_)
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), sum_filter, sum_sdiff_eq_sub, sub_div]
  · simp only [primeLog, sum_filter]
  · intro p hp
    rw [PrimeEstimate.mem_primes] at *
    exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
      (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

end ErdosWoods.Comparison.Orders.Discount
