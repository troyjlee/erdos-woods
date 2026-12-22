import OrdersD5Extension
import OrdersD5Level

/-! # Uniform vanishing of the extension allowance for polynomial windows -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}


theorem extension_eventually (K : Type) [Field K] [NumberField K] (α : Type) [Fintype α]
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ Δ : ℕ, Δ ≤ (l^8)^38 →
      (Fintype.card α:ℝ) * (2*bound K l*Δ/((l^8)^40:ℕ)) ≤ δ := by
  let C := (Fintype.card α:ℝ)*2*(4*finrank ℚ K + 2)
  have h : Tendsto (fun l : ℕ => C / (l:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds hδ),eventually_ge_atTop 1] with l hl hm
  intro Δ hΔ
  have hl₀ : (1:ℝ) ≤ l := by exact_mod_cast hm
  have hl₁ : (0:ℝ) < l := zero_lt_one.trans_le hl₀
  refine le_trans ?_ hl.le
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hl₁]
  have hΔ' : (Δ:ℝ) ≤ ((l:ℝ)^8)^38 := by exact_mod_cast hΔ
  simp only [Nat.cast_pow]
  calc
    _ ≤ (Fintype.card α:ℝ) * (2*bound K l*((l:ℝ)^8)^38) * l := by
      unfold bound; gcongr
    _ = C * (l:ℝ)^312 := by unfold C bound; ring
    _ ≤ _ := by
      rw [←pow_mul]
      exact mul_le_mul_of_nonneg_left (power_le hl₀ (by decide)) (by unfold C; positivity)

#print axioms extension_eventually
end ErdosWoods.Comparison.Orders.Tree.Tuning
