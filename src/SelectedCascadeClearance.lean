import SelectedCascadeCounter
/-! Sublinear cost of the common truncation and the global moment estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (τ : F →+* ℂ) (w : Port P n → ℂ) {α : ℝ}
open Hermite

variable {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)

variable {r ε M : ℝ} {H h : ℕ} {g : Sheet (board P Δ) N}
  {σ : K →+* ℂ}

variable {S : InfinitePlace K → Sheet (board P Δ) N}


def cost (S : InfinitePlace K → Sheet (board P Δ) N) :=
  (𝔼 σ : K →+* ℂ, (S (InfinitePlace.mk σ)).toGauge.moment (clean P Δ σ)) +
    ∑ d ∈ Δᶜ, P.weight d / 2

omit [NumberField K] in
theorem overhead_small (P : Mux K A J D N) (Δ : Finset D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, overhead Δ (cells P n) ≤ (n:ℝ) * ε := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hb : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ) + log (cells P n)/(n:ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_apply,cells] using
      (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop ht).add (P.tends_log_card.comp ht)
  have hd : Tendsto (fun n : ℕ => overhead Δ (cells P n)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [overhead,add_div,mul_div_assoc,mul_zero,add_zero] using
      (hb.const_mul (Fintype.card Δ:ℝ)).add (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop ht)
  filter_upwards [hd.eventually (gt_mem_nhds he),ht.eventually (eventually_gt_atTop 0)]
    with n h hn
  rw [mul_comm]
  exact ((div_lt_iff₀ hn).mp h).le

theorem clearance (S : InfinitePlace K → Sheet (board P Δ) N) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : (K →+* ℂ) → D → ℝ, (∀ d, 𝔼 σ, y σ d ≤ 1) →
      (𝔼 σ, ceiling S n ε y σ) ≤ n * (cost S + 3*ε) := by
  have ha := eventually_all.mpr (fun σ : K →+* ℂ =>
    (Noise.limit (S (InfinitePlace.mk σ)).toGauge (clean P Δ σ)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ he)))
  filter_upwards [ha,overhead_small P Δ he] with n hh ho
  intro y hy
  have hm := expect_le_expect (s:=univ) fun σ _ => (hh σ).le
  simp only [ceiling,bill,cost,expect_add_distrib,Fintype.expect_const,
    ←mul_expect,expect_sum_comm] at hm ⊢
  have hi : (∑ d ∈ Δᶜ, P.weight d / 2 * 𝔼 σ, y σ d) ≤
      ∑ d ∈ Δᶜ, P.weight d / 2 := by
    apply sum_le_sum
    exact fun d _ => mul_le_of_le_one_right (by have := P.weight_pos d; positivity) (hy d)
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n),ho]

#print axioms clearance
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
