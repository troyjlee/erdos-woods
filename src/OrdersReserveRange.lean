import OrdersReserveDigits

/-! # Growth, coverage and reserve bounds for the face predictor -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue Residue.Family
variable {K : Type} [Field K] [NumberField K] {D m : ℕ}
    {v : FinPlace K} {α : Type} {penalty : α → ℝ}

theorem whole_nonneg (hd : 1 < D) : 0 ≤ whole m D l := by
  have h₁ : 0 ≤ log D := log_nonneg (by exact_mod_cast hd.le)
  unfold whole;positivity

theorem whole_tendsto (m : ℕ) (hd : 1 < D) :
    Tendsto (whole m D) atTop atTop :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by positivity : (0:ℝ) < ↑(2^m:ℕ))).atTop_mul_const
      (log_pos (by exact_mod_cast hd))

theorem whole_limit (m : ℕ) (D : ℕ) :
    ∀ᶠ l : ℕ in atTop, whole m D l ≤ ↑(l^8:ℕ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((2^m:ℕ):ℝ)*log D)),eventually_ge_atTop 1] with l hl hg
  rw [whole,mul_right_comm,Nat.cast_pow]
  simpa using absorb (by exact_mod_cast hg : (1:ℝ) ≤ l) (by decide : 1+1 ≤ 8) hl

theorem width₀_nonneg (v : FinPlace K) (hd : 1 < D) :
    0 ≤ width₀ v m D G := by
  apply add_nonneg _ (whole_nonneg hd)
  have h := log_nonneg (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card (Res v))
  unfold Width.start; positivity

theorem width₀_bounds (v : FinPlace K) (m : ℕ) (hd : 1 < D) :
    ∀ᶠ G : ℕ in atTop, (G:ℝ)^99 ≤ width₀ v m D G ∧ width₀ v m D G ≤ (G:ℝ)^104 := by
  let C : ℝ := ((2^m:ℕ):ℝ)*log D
  have hlog := log_pos (by exact_mod_cast hd : (1:ℝ) < D)
  have hc : 0 < C := by unfold C;positivity
  have h₀ : 0 ≤ Width.start v := by
    have h := log_nonneg (by exact_mod_cast Fintype.card_pos : (1:ℝ) ≤ Fintype.card (Res v))
    unfold Width.start; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/C)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Width.start v+C)),
    eventually_ge_atTop 1] with G hG hG' hg
  have hg' : (1:ℝ) ≤ G := by exact_mod_cast hg
  rw [width₀,whole,mul_right_comm,Nat.cast_pow G]
  change (G:ℝ)^99 ≤ Width.start v + C*G^100 ∧ Width.start v + C*G^100 ≤ (G:ℝ)^104
  constructor
  · have he := (div_le_iff₀' hc).mp hG
    rw [show (100:ℕ) = 99+1 by decide, pow_succ' (G:ℝ) 99,←mul_assoc]
    exact (le_mul_of_one_le_left (by positivity) he).trans (le_add_of_nonneg_left h₀)
  · refine le_trans ?_ (absorb hg' (by decide : 100+1 ≤ 104) hG')
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right h₀ (one_le_pow₀ hg')) _

theorem width_trimmed (v : FinPlace K) (hd : 1 < D) (i : Fin G → α) :
    width (v:=v) (m:=m) (D:=D) (size l penalty i) ≤ width₀ v m D G := by
  have h := log_nonneg (by exact_mod_cast hd.le : (1:ℝ) ≤ D)
  unfold width width₀ whole
  rw [Nat.cast_mul]
  gcongr
  exact size_le _

theorem clearance {W lower : ℝ} (hg : (4:ℝ) ≤ G)
    (hw : (G:ℝ)^99 ≤ W) (hB : lower ≤ (G:ℝ)^95) (hl : log l ≤ (G:ℝ)^95) :
    (G:ℝ) * depth G + log l + max lower 0 ≤ W := by
  have hg' : (1:ℝ) ≤ G := by linarith
  have h₁ : max lower 0 ≤ (G:ℝ)^95 := max_le hB (by positivity)
  unfold depth
  linarith only [hw,h₁,hl,absorb hg' (by decide : 6+1 ≤ 95) le_rfl,
    absorb hg' (by decide : 95+1 ≤ 99) hg, show (0:ℝ) ≤ G^95 by positivity]

#print axioms width₀_bounds
end ErdosWoods.Comparison.Orders.Tree.Tuning
