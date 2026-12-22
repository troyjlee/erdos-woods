import OrdersClockAllowance

/-! # Quadratic startup margin for the cofinal sequence -/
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

open Residue
variable {K : Type} [Field K] [NumberField K] {D a b d m k : ℕ}
  {v : FinPlace K} {L : Low K D} {s : Shape} (R : Rig L v)
  (F : Family v D b d s m) (ha : 0 < a)


open Residue.Family
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
variable {c C : ℝ}

theorem init_slack {η : ℝ} {s : Shape}
    (hg : (10:ℝ) ≤ G) (hs : (Fintype.card s.Leaf:ℝ) ≤ G)
    (hk : (k:ℝ) ≤ G) (ht : η = tolerance G) :
    Palette.Instructions.excess G s k η ≤ 1 := by
  subst η
  have hg' : (1:ℝ) ≤ G := by linarith
  have hg₀ : (0:ℝ) < G := by linarith
  unfold Palette.Instructions.excess tolerance
  calc
    _ ≤ (G:ℝ) * (G * (G*(1/(G:ℝ)^1000))) := by gcongr
    _ = (G:ℝ)^3 / G^1000 := by ring
    _ ≤ _ := (div_le_one (by positivity)).mpr (power_le hg' (by decide))

theorem init_margin (R : Rig L v) (s : Shape) (k : ℕ) (C c : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ b : ℕ, 0 < b → b ≤ (l^8)^721 →
      initialCost (s:=s) (b:=b) β R C c l +
        Palette.Instructions.excess (l^8) s k (tolerance (l^8)) ≤ margin l := by
  let A : ℝ := Fintype.card s.Leaf*5768 + gates s*(2*5768 + 3)
  let B : ℝ := Fintype.card s.Leaf*headroom β C c +
    gates s * scale β R.δ - start v + log (ModO.repConstant β+1) + 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A+1)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B),
      levels.eventually (eventually_ge_atTop (Fintype.card s.Leaf)),
      levels.eventually (eventually_ge_atTop k),
      levels.eventually (eventually_ge_atTop 10),eventually_ge_atTop 1]
    with l hA hB hs hk hG hl
  intro b hb hb'
  have hlog : log b ≤ 5768*l := by
    have h := log_le_log (by exact_mod_cast hb : (0:ℝ) < b) (Nat.cast_le.mpr hb')
    rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at h
    norm_num at h
    linarith only [h,log_le_sub_one_of_pos (by exact_mod_cast hl : (0:ℝ) < l)]
  have hi := init_slack (by exact_mod_cast hG : (10:ℝ) ≤ ↑(l^8:ℕ))
    (by exact_mod_cast hs : (Fintype.card s.Leaf:ℝ) ≤ ↑(l^8:ℕ))
    (by exact_mod_cast hk : (k:ℝ) ≤ ↑(l^8:ℕ)) rfl
  have hh : A*l+B ≤ margin l := by
    unfold margin
    linarith only [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) l),hB]
  refine le_trans ?_ hh
  unfold initialCost A B
  linarith only [hi,mul_le_mul_of_nonneg_left hlog
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card s.Leaf)),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (gates s))]

#print axioms init_margin
end ErdosWoods.Comparison.Orders.Tree.Tuning
