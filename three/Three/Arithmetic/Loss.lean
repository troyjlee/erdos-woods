import Three.Arithmetic.Trim

/-! # A two-parameter error estimate after returning to the local length -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Arithmetic
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

variable {T : w673368} {s : w816080} {k u m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}


def transfer (k : ℕ) (c γ ν ε : ℝ) :=
  14 * (k:ℝ) * (width k:ℝ) * ε / ν +
    (|c-γ|+2*c)*(2*((width k:ℝ)*ε))

theorem transfer_le {c γ ν : ℝ} (hk : 1 ≤ k) (hν : 1 ≤ k*ν) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hc' : c ≤ (k:ℝ)*k) (hg : 0 ≤ γ) (hg' : γ ≤ k) :
    transfer k c γ ν ε ≤ 1200*(k:ℝ)^5*ε := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have kn : (k:ℝ) ≤ k*k := by nlinarith
  have pos : 0 < ν := pos_of_mul_pos_right (one_pos.trans_le hν) kp
  have coef : |c-γ|+2*c ≤ 4*((k:ℝ)*k) := by
    have ab := abs_sub_le_iff.mpr (show c-γ ≤ (k:ℝ)*k ∧ γ-c ≤ (k:ℝ)*k from by
      constructor <;> linarith only [hc,hc',hg,hg',kn])
    linarith
  have first : 14*(k:ℝ)*width k*ε / ν ≤ 14*k*width k*ε*k := by
    rw [div_le_iff₀ pos,mul_assoc _ (k:ℝ) ν]
    exact le_mul_of_one_le_right (by positivity) hν
  have last := mul_le_mul_of_nonneg_right coef (show 0 ≤ 2*((width k:ℝ)*ε) by positivity)
  refine (add_le_add first last).trans ?_
  unfold width
  push_cast
  linarith only [mul_nonneg (pow_nonneg kp 5) hε]

theorem transfer_budget {c γ ν : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hu : k ≤ u)
    (hν : 1 ≤ k*ν) (pay : k^5 * m ≤ u^6)
    (hc : 0 ≤ c) (hc' : c ≤ (k:ℝ)*k) (hg : 0 ≤ γ) (hg' : γ ≤ k) :
    transfer k c γ ν (delta u) ≤ 1/(m:ℝ) := by
  refine (transfer_le hk hν (delta_nonneg _) hc hc' hg hg').trans ?_
  have mup : 0 < m := hm
  have uup : 0 < u := hk.trans hu
  have bound : (k:ℝ)^5*m ≤ (u:ℝ)^6 := by exact_mod_cast pay
  rw [delta,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [bound]

theorem lattice_lower (hk : 1 ≤ k) (hu : k ≤ u) (pay : k^5*m ≤ u^6) :
    2*m ≤ (rate u)^60 := by
  have one : 1 ≤ u := hk.trans hu
  have le : m ≤ u^6 := (Nat.le_mul_of_pos_left m (pow_pos hk 5)).trans pay
  unfold rate
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul (by decide +kernel) (le.trans (Nat.pow_le_pow_right one (by decide)))

#print axioms transfer_budget
end ErdosWoods.Three.Arithmetic
