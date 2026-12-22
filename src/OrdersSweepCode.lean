import OrdersTrainCost
import OAI.NumberTheory.Beal.SectorTap.SweepPrice
import Mathlib.NumberTheory.NumberField.House

/-!
# A single sweep coordinate with known congruence

For each embedding encode the scaled prediction error. A previously
revealed residue and predictor suffice to decode the integral row value,
even for a nonlinear predictor with no conjugation assumption.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Real
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y] [Nonempty Y]
  {A : Type} [Fintype A]
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X} {I : Sector} {t h : ℝ}

abbrev Emb (K : Type) [Field K] := K →+* ℂ


def residual (m : ℕ) (x : 𝓞 K) (p : Emb K → ℂ) (σ : Emb K) :=
  (σ x - p σ)/(m:ℂ)

def code (m : ℕ) (x : 𝓞 K) (p : Emb K → ℂ) (σ : Emb K) :=
  ⌊(residual m x p σ).re + (residual m x p σ).im⌋

theorem unit_test {x : 𝓞 K} (h : ∀ σ : Emb K, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (h σ)
  have hm := abs_lt.mp (h ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply,Complex.conj_re,Complex.conj_im] at hm
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg,abs_eq_max_neg,max_add,add_max,add_max]
  simp only [max_lt_iff]
  exact ⟨⟨hp.2,hm.2⟩,by linarith,by linarith⟩

theorem recover {x y : 𝓞 K} {p : Emb K → ℂ} (h : modO m x = modO m y)
    (hc : code m x p = code m y p) : x = y := by
  obtain ⟨d,hd⟩ := modO_eq_zero.mp (show modO m (x-y) = 0 by rw [map_sub,h,sub_self])
  suffices d = 0 by exact sub_eq_zero.mp (by rw [hd,this,mul_zero])
  apply unit_test
  intro σ
  have hr : residual m x p σ - residual m y p σ = σ d := by
    rw [residual,residual,←sub_div,sub_sub_sub_cancel_right,←map_sub,show (x:K) - y = ↑(x-y:𝓞 K) from rfl,hd]
    change σ (algebraMap (𝓞 K) K ((m : 𝓞 K)*d)) / (m:ℂ) = σ d
    rw [map_mul,map_natCast,map_mul,map_natCast]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m)
  rw [← hr,Complex.sub_re,Complex.sub_im,sub_add_sub_comm]
  exact Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hc σ)

#print axioms recover
end ErdosWoods.Comparison.Orders.Tree.Sweep
