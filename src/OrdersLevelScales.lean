import OrdersArrayAccount

/-! # Parameters for the simultaneous level and tensor sweeps -/
set_option maxRecDepth 13000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}


def pitch (G : ℕ) : ℝ := 1/(G:ℝ)^1600
def slack (G : ℕ) : ℝ := 1/(G:ℝ)^500
def unit (G : ℕ) : ℝ := 1/(G:ℝ)^3500
def high (G : ℕ) : ℝ := (G:ℝ)^1200
def time (G : ℕ) : ℝ := (G:ℝ)^300
def depth (G : ℕ) : ℝ := (G:ℝ)^6
def span (G : ℕ) : ℝ := (G:ℝ)^250
def cap (G : ℕ) : ℝ := (G:ℝ)^824
def upper (m G : ℕ) : ℝ := high G - Deck.bias m (cap G) (span G)
def precision (l : ℕ) : ℝ := 1/(l:ℝ)^4
def deficit (l : ℕ) : ℝ := (l:ℝ)^5
def margin (l : ℕ) : ℝ := (l:ℝ)^2

theorem power_le {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (h : m ≤ n) : x^m ≤ x^n :=
  pow_le_pow_right₀ hx h

theorem absorb {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (h : m+1 ≤ n) {z : ℝ} (hz : z ≤ x) :
    z*x^m ≤ x^n := by
  exact
    (mul_le_mul_of_nonneg_right hz (show 0 ≤ x^m by positivity)).trans
      (by rw [←pow_succ']; exact power_le hx h : x*x^m ≤ x^n)

theorem large (n : ℕ) :
    ∀ᶠ l : ℕ in atTop, ((l:ℝ)^8)^n ≤ exp (l/4) := by
  have h₀ := (tendsto_exp_div_pow_atTop (8*n)).eventually (eventually_ge_atTop ((4:ℝ)^(8*n)))
  have ht : Tendsto (fun l : ℕ => (l:ℝ)/4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually h₀,eventually_ge_atTop 1] with l h hl
  have hc : (0:ℝ) < l := by exact_mod_cast hl
  rw [←pow_mul]
  have h' := (le_div_iff₀ (show (0:ℝ) < (l/4)^(8*n) by positivity)).mp h
  rw [←mul_pow,show 4*((l:ℝ)/4) = l by ring] at h'
  exact h'

theorem slow (x : ℝ) :
    ∀ᶠ l : ℕ in atTop, x * log l ≤ l := by
  have ht : Tendsto (fun y : ℝ => log y / y^((1:ℝ))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have hz := (ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul x
  simp only [Function.comp_def,rpow_one,mul_zero] at hz
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with l h hl
  rw [←mul_div_assoc,div_lt_iff₀ (by exact_mod_cast hl : (0:ℝ)<l),one_mul] at h; exact h.le

theorem levels : Tendsto (fun l : ℕ => l^8) atTop atTop :=
  tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)

#print axioms large
end ErdosWoods.Comparison.Orders.Tree.Tuning
