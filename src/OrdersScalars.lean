import OrdersPrimeCredit

/-!
# An explicit common scalar for the offset orders

The offset is allowed on every direction, so the inverse product of
the rational primes with their specified multiplicities suffices.
No minima estimate is needed for these orders.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]

namespace Ledger
variable (M : Ledger ι) (q : ι → ℕ)

def scalar (K : Type) [Field K] (D : Band) : K :=
  ∏ i, ∏ p ∈ M.primes D i, ((p.val:K)⁻¹)^q i

theorem scalar_ne (D : Band) : M.scalar q K D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr
    fun p _ => pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero))

omit [NumberField K] in
theorem size (w : InfinitePlace K) : w (M.scalar q K D) = exp (-M.total q D) := by
  simp only [scalar,map_prod,map_pow,map_inv₀,total,←Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,←Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (prime_pos _),inv_pow]
  simp

theorem local_size (v : FinPlace K) : v.abv (M.scalar q K D) = exp (M.rate q D v.place) := by
  simp only [scalar,map_prod,map_pow,map_inv₀,rate,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hh (p : Nat.Primes) (h : v.resPrime ≠ p) : v.abv p.val = 1 := by
    have hne : v.resPrime.val ≠ p.val := fun e => h (Subtype.ext e)
    have hn := (v.prime_mem_iff _ p.property).not.mpr hne
    simpa using (v.abv_eq_one_iff _).mpr hn
  change _ = exp ((q i:ℝ)*primePart (M.primes D i) _ (.fin v))
  by_cases h : v.resPrime ∈ M.primes D i
  · rw [Finset.prod_eq_single_of_mem _ h]
    · simp [primePart,h,Real.exp_nat_mul,Real.exp_log (prime_pos _),v.abv_resPrime]
    · intro p _ hp
      rw [hh p (Ne.symm hp),inv_one,one_pow]
  rw [Finset.prod_eq_one (fun p hp => ?_)]
  · simp [primePart,h]
  have ne : v.resPrime ≠ p := fun e => h (e.symm ▸ hp)
  rw [hh p ne,inv_one,one_pow]

theorem top (hp : Distribution) {d : ℝ} (h : d < M.target q)
    (C : ℝ) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∀ hg : 0 < g, ∀ᶠ t in atTop,
      C - M.total q (logBand hg t) ≤ -(logBand hg t).hi*d := by
  simpa using M.room q hp h 0 C

end Ledger
#print axioms Ledger.local_size
#print axioms Ledger.size
end ErdosWoods.Comparison.Orders.Discount
