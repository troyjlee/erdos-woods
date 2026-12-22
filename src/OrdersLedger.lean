import OrdersD3

/-!
# Denominator counts for the two quadratic columns

One index is used for each frequency piece in each of the four invertible
classes modulo twelve. An offset order costs the same on both rows.
A principal order is assigned to the first row only.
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
open scoped Topology
variable {ι : Type} [Fintype ι]

structure Ledger (ι : Type) where
  band : ι → Band
  cls : ι → ℕ
  unit : ∀ i, (cls i).Coprime 12
  low : ∀ i, cls i < 12
  apart : ∀ i j, cls i = cls j → ∀ u : ℝ, u ∈ band i → u ∈ band j → i = j

namespace Ledger
variable (M : Ledger ι) (q : ι → ℕ)

def primes (D : Band) (i : ι) :=
  (denominators (M.band i) D).filter (fun p => p.val % 12 = M.cls i)

omit [Fintype ι] in
theorem active {p : Nat.Primes} {i : ι} (h : p ∈ M.primes D i) :
    ∀ u ∈ D, u / p.val ∈ M.band i := by
  intro u hu
  exact (Band.mem_scale ..).mp ((denominators_band (Finset.mem_filter.mp h).1) hu)

omit [Fintype ι] in
theorem unique {p : Nat.Primes} {i j : ι} (hi : p ∈ M.primes D i) (hj : p ∈ M.primes D j) :
    i = j :=
  M.apart i j ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2) _
    (M.active hi _ ⟨le_rfl,D.lt⟩) (M.active hj _ ⟨le_rfl,D.lt⟩)

omit [Fintype ι] in
theorem persistent {D' : Band} (h : D' ≤ D) (i : ι) : M.primes D i ⊆ M.primes D' i := by
  simpa [primes] using Finset.filter_subset_filter (fun p : Nat.Primes => p.val % 12 = M.cls i)
    (denominators_anti (M.band i) h)

theorem regular {G : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, G v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v : FinPlace K, ∀ i, v.resPrime ∈ M.primes D i → G v := by
  choose b hb using fun i => denominators_eventually (M.band i) h
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨B,fun D hd v i hp =>
    hb i D ((hB (Set.mem_range_self i)).trans hd) v (Finset.mem_filter.mp hp).1⟩

theorem finite (D : Band) : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.resPrime ∉ M.primes D i :=
  eventually_all.mpr fun i => (finite_primes (M.primes D i)).eventually_cofinite_notMem

def total (D : Band) :=
  ∑ i, (q i:ℝ) * ∑ p ∈ M.primes D i, log p.val

def rate (D : Band) (v : Place K) :=
  ∑ i, (q i:ℝ) * primePart (M.primes D i) (fun p => log p.val) v

def density (g : ℝ) :=
  ∑ i, (q i:ℝ) * ((1/(M.band i).lo - exp g/(M.band i).hi)/4)

def target := ∑ i, (q i:ℝ) * (M.band i).width / 4

theorem mean (D : Band) :
    HasMean (M.rate (K:=K) q D) (M.total q D) :=
  hasMean_sum (fun _ _ => (primePart_mean K _ _).const_mul _)

theorem idle (w : InfinitePlace K) : M.rate q D (.inf w) = 0 := by
  simp [rate,primePart]

theorem off (he : ∀ i, v.resPrime ∉ M.primes D i) : M.rate q D v.place = 0 := by
  change M.rate q D (.fin v) = 0
  simp [rate,primePart,he]

theorem on {i : ι} (he : v.resPrime ∈ M.primes D i) :
    M.rate q D v.place = q i * log v.resPrime.val := by
  unfold rate
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · change (q i:ℝ) * primePart (M.primes D i) _ (.fin v) = _
    simp [primePart,he]
  intro j _ hne
  have hn : v.resPrime ∉ M.primes D j := fun h => hne (M.unique h he)
  change (q j:ℝ) * primePart (M.primes D j) _ (.fin v) = _
  simp [primePart,hn]

theorem rate_nonneg (w : Place K) : 0 ≤ M.rate q D w := by
  cases w with
  | inf w => rw [M.idle]
  | fin w =>
    by_cases h : ∀ i, w.resPrime ∉ M.primes D i
    · rw [M.off q h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [M.on q hi]
    exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le

theorem target_eq : M.density q 0 = M.target q := by
  simp only [target,density,Band.width,exp_zero,mul_div_assoc]

theorem nonneg : 0 ≤ M.target q :=
  Finset.sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (M.band i).width_pos.le) (by norm_num)

theorem cont : Continuous (M.density q) := by
  unfold density
  fun_prop

/-- Only this statement about the prime classes is used in computing
the asymptotic volume of all the local boxes. -/
def Distribution : Prop := ∀ a : ℕ, a.Coprime 12 → a < 12 →
  ∀ (E : Band) {g : ℝ} (hg : 0 < g), g < E.len →
    Tendsto (fun t => (∑ p ∈ (denominators E (logBand hg t)).filter
      (fun p => p.val % 12 = a), log p.val) / exp t)
      atTop (𝓝 ((1/E.lo - exp g/E.hi)/4))

theorem converge (hp : Distribution) {g : ℝ} (hg : 0 < g)
    (h : ∀ i, g < (M.band i).len) :
    Tendsto (fun t => M.total q (logBand hg t) / exp t) atTop (𝓝 (M.density q g)) := by
  simp only [total,density,Finset.sum_div,mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => ?_
  simpa only [primes,Finset.sum_div] using
    (hp _ (M.unit i) (M.low i) _ hg (h i)).const_mul (q i:ℝ)

end Ledger
#print axioms Ledger.mean
#print axioms Ledger.converge
end ErdosWoods.Comparison.Orders.Discount
