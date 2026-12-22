import SelectedMetricLattice
import SelectedCascadeAuxiliary
import OAI.NumberTheory.Beal.Gauss.Core

/-!
# Simultaneous correction at infinity

At each infinite place we may subtract a different tensor with
a fixed control on all its conjugates. The same integral scalars
work in all dimensions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A] [CharZero A]
  [Fintype X] {i : K →+* A}

theorem selectors (K : Type) [Field K] [NumberField K] {M : ℕ} (hM : 0 < M)
    (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → n*(R + log M + 1) ≤ log N →
       ∃ c : InfinitePlace K → 𝓞 K, ∀ σ : K →+* ℂ, ∀ v : InfinitePlace K,
        ‖σ (c v : K) * (M:ℂ)^n - (if InfinitePlace.mk σ = v then (N:ℂ) else 0)‖ ≤
        N*exp (-(n:ℝ)*R) := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ σ : K →+* ℂ, Metric.radius σ ≤ n := by
    exact (eventually_all).mpr fun σ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ev] with n hn
  intro N hN h
  let f (v : InfinitePlace K) (σ : K →+* ℂ) :=
    if InfinitePlace.mk σ = v then (N:ℂ)/(M:ℂ)^n else 0
  have ha (v : InfinitePlace K) := Metric.round (f v) (fun σ => by
    simp only [f,InfinitePlace.mk_conjugate_eq]; split <;> simp)
  choose c hc using ha
  refine ⟨c,fun σ v => ?_⟩
  have hw : f v σ * (M:ℂ)^n = (if InfinitePlace.mk σ = v then (N:ℂ) else 0) := by
    unfold f
    split <;> simp [pow_ne_zero n (by exact_mod_cast hM.ne' : (M:ℂ) ≠ 0)]
  rw [← hw,← sub_mul,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ exp n * (M:ℝ)^n := by
      gcongr
      exact (hc v σ).trans ((hn σ).trans (by linarith [add_one_le_exp (n:ℝ)]))
    _ ≤ _ := by
      conv_lhs => rhs; lhs; rw [← exp_log (by positivity : (0:ℝ) < M)]
      conv_rhs => lhs; rw [← exp_log (by positivity : (0:ℝ) < N)]
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      linarith

def corrected (i : K →+* A) (N M n : ℕ) (c : InfinitePlace K → 𝓞 K)
    (T : X → A) (L : InfinitePlace K → X → A) : X → A :=
  (N:A) • T - ∑ v, (i (c v : K) * (M:A)^n) • L v

omit [CharZero A] in
theorem corrected_bound (N M n : ℕ) (c : InfinitePlace K → 𝓞 K)
    (T : X → A) (L : InfinitePlace K → X → A)
    (τ : A →+* ℂ) :
    (∑ x, ‖τ (corrected i N M n c T L x)‖) ≤
      N * (∑ x, ‖τ ((T - L (InfinitePlace.mk (τ.comp i))) x)‖) +
      ∑ v, ‖(τ.comp i) (c v:K) * (M:ℂ)^n -
        (if InfinitePlace.mk (τ.comp i) = v then (N:ℂ) else 0)‖ *
          (∑ x, ‖τ (L v x)‖) := by
  let w := InfinitePlace.mk (τ.comp i)
  let a (v : InfinitePlace K) := (τ.comp i) (c v:K) * (M:ℂ)^n
  let b (v : InfinitePlace K) := if w = v then (N:ℂ) else 0
  have e (x : X) : τ (corrected i N M n c T L x) =
      (N:ℂ)*τ ((T-L w) x) - ∑ v, (a v - b v) * τ (L v x) := by
    simp only [corrected,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,map_sub,map_sum,smul_eq_mul,
      map_mul,map_natCast,map_pow,sub_mul,sum_sub_distrib,a,b,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,RingHom.comp_apply]
    ring
  simp only [mul_sum]
  rw [sum_comm (f:=fun v x => ‖a v-b v‖ * ‖τ (L v x)‖),← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    rw [e x]
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Complex.norm_natCast]
    · simpa only [norm_mul] using norm_sum_le (univ : Finset (InfinitePlace K))
        (fun v => (a v-b v)*τ (L v x))

omit [CharZero A] in
theorem select_arch (i : K →+* A) (R : ℝ) {M : ℕ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < N → n*(2*R + log M + 1) ≤ log N →
      ∃ c : InfinitePlace K → 𝓞 K, ∀ {X : Type} [Fintype X] (T : X → A)
        (L : InfinitePlace K → X → A) (a : (K →+* ℂ) → ℝ),
        (∀ σ, -(n:ℝ) * R ≤ a σ) →
        (∀ v, Arch i (L v) (fun _ => n*R)) →
        (∀ τ : A →+* ℂ, ∑ x, ‖τ ((T - L (InfinitePlace.mk (τ.comp i))) x)‖ ≤
            exp (a (τ.comp i))) →
        Arch i (corrected i N M n c T L)
          (fun σ => a σ + log N + log (Fintype.card (InfinitePlace K) + 1)) := by
  filter_upwards [selectors K hM (2*R)] with n hn
  intro N hN hs
  obtain ⟨c,hc⟩ := hn N hN hs
  refine ⟨c,?_⟩
  intro Y _ T L a ha hL hA τ
  let σ := τ.comp i
  apply (corrected_bound (i:=i) N M n c T L τ).trans
  have hpt (v : InfinitePlace K) := mul_le_mul (hc σ v) (hL v τ)
    (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  calc
    _ ≤ N * exp (a σ) + ∑ _v : InfinitePlace K, N * exp (-(n:ℝ)*(2*R))*exp (n*R) :=
      add_le_add (mul_le_mul_of_nonneg_left (hA τ) (by positivity))
        (sum_le_sum fun v _ => hpt v)
    _ ≤ N * exp (a σ) + ∑ _v : InfinitePlace K, N * exp (a σ) := by
      simp only [mul_assoc,← exp_add]
      refine add_le_add le_rfl (sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
      linarith [ha σ]
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,exp_add,exp_add,exp_log (by positivity),
        exp_log (by positivity)]
      dsimp [σ]
      ring

end ErdosWoods.Comparison.Orders.Cascade
