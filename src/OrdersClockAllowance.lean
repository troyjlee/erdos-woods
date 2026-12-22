import OrdersClockCard

/-! # Upper allowances for padding errors and level changes -/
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

open Palette
variable {K : Type} [Field K] [NumberField K] {D k : ℕ}
    {ι : Type} [Fintype ι] {s : Shape} {M : Mesh ι} {A : Pattern K s k ι}


theorem slack_atom (hg : (2:ℝ) ≤ G) {x : ℝ} (hx : x ≤ G) :
    x * tolerance G ≤ slack G := by
  have hg₀ : (0:ℝ) < G := by linarith
  unfold slack tolerance
  rw [←mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans
    (by rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_succ']
        exact power_le (by linarith) (by decide))

theorem pad (hg : (2:ℝ) ≤ G) {x : ℝ} (hx : x ≤ G) :
    x * pitch G ≤ slack G := by
  have hg₀ : (0:ℝ) < G := by linarith
  unfold pitch slack
  rw [←mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans
    (by rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_succ']
        exact power_le (by linarith) (by decide))

theorem display_error {J : ℕ} (hg : (4:ℝ) ≤ G) (hl : (Fintype.card s.Leaf:ℝ) ≤ G)
    (he : (finrank ℚ K:ℝ) ≤ G) (hk : (k:ℝ) ≤ G) (hi : (J:ℝ) ≤ G^7) :
    span G*(G * (Fintype.card s.Leaf *
        (finrank ℚ K * ((k:ℝ)*tolerance G)))) +
      time G * (J*(2*slack G)) ≤ 1 := by
  have hg₀ : (0:ℝ) < G := by linarith
  have hg' : (1:ℝ) ≤ G := by linarith
  have h₁ : span G*(G * (Fintype.card s.Leaf *
        (finrank ℚ K * ((k:ℝ)*tolerance G)))) ≤ 1/2 := by
    unfold span tolerance
    calc
      _ ≤ (G:ℝ)^250*(G * (G * (G * (G*(1/(G:ℝ)^1000))))) := by gcongr
      _ = 1/(G:ℝ)^746 := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [power_le hg' (by decide : 2 ≤ 746)]
  have h₂ : time G * (J*(2*slack G)) ≤ 1/2 := by
    unfold time slack
    calc
      _ ≤ (G:ℝ)^300 * (G^7*(2*(1/(G:ℝ)^500))) := by gcongr
      _ = 2/(G:ℝ)^193 := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [power_le hg' (by decide : 1 ≤ 193)]
  linarith only [h₁,h₂]

theorem marker_error {J b : ℕ} (hg : (10:ℝ) ≤ G) (hJ : (J:ℝ) ≤ G^7) (hb : 0 < b)
    {I : Sector} (d : Direction (pitch G) s I) :
    (4*unit G + 2*J*unit G + unit G) * G ≤ I.mass*b/2 := by
  have hg₀ : (0:ℝ) < G := by linarith
  have hg' : (1:ℝ) ≤ G := by linarith
  have hm : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hx : 1 ≤ (G:ℝ)^7 := one_le_pow₀ hg'
  have he : (1400:ℝ) ≤ G^292 := by
    have ht := pow_le_pow_left₀ (by norm_num) hg 4
    linarith only [ht,power_le hg' (by decide : 4 ≤ 292)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right I.mass_pos.le hm) (by norm_num))
  rw [d.mass]
  unfold unit pitch
  calc
    _ ≤ (4*(G:ℝ)^7 * (1/G^3500) + 2*G^7*(1/(G:ℝ)^3500) +
        G^7*(1/(G:ℝ)^3500)) * G := by
      have hh : (4:ℝ) ≤ 4*G^7 := by linarith
      gcongr
      exact le_mul_of_one_le_left (by positivity) hx
    _ = 7/(G:ℝ)^3492 := by field_simp;ring
    _ ≤ _ := by
      rw [show (3492:ℕ) = 3200 + 292 by decide,pow_add]
      rw [div_pow,one_pow,←pow_mul]
      field_simp
      rw [show (3492:ℕ) = 1600*2+292 by decide,pow_add]
      linarith only [mul_le_mul_of_nonneg_left he
        (show (0:ℝ) ≤ G^(1600*2) by positivity)]

#print axioms marker_error
end ErdosWoods.Comparison.Orders.Tree.Tuning
