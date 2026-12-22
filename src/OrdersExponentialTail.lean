import OrdersClockInitial

/-! # Exponentially small coding tails at the maximum run length -/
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


theorem exp_tail (hg : (10:ℝ) ≤ G) {n u y x : ℝ} (hl : 0 ≤ x)
    (hne : 0 ≤ n) (hn : n ≤ (G:ℝ)^722) (hu : u ≤ G^106)
    (hy : 0 ≤ y) (hy' : y ≤ G)
    (he : (G:ℝ)^5700 ≤ exp (x/4)) :
    y * (high G*(n*(4*exp (-x))) +
      2*(high G*n*u*exp (-x/4))) ≤ unit G := by
  have hg' : (1:ℝ) ≤ G := by linarith
  have hg₀ : (0:ℝ) < G := by linarith
  have hx : exp (-x) ≤ exp (-x/4) := exp_le_exp.mpr (by linarith)
  have hj : (1:ℝ) ≤ G^106 := one_le_pow₀ hg'
  have ho : exp (-x/4) ≤ 1/(G:ℝ)^5700 := by
    rw [neg_div,exp_neg,←one_div]
    gcongr
  have hb : high G * n * u ≤ high G * n * G^106 :=
    mul_le_mul_of_nonneg_left hu (mul_nonneg (pow_nonneg hg₀.le 1200) hne)
  unfold high at *
  calc
    _ ≤ y * (G^1200*(n*(4*G^106*exp (-x/4))) +
          2*(G^1200*n*G^106*exp (-x/4))) := by
      have : 4 ≤ 4*(G:ℝ)^106 := by linarith
      gcongr
    _ = y * (6 * (G:ℝ)^1200 * n * G^106 * exp (-x/4)) := by ring
    _ ≤ G * (G * (G:ℝ)^1200 * G^722 * G^106 * (1/G^5700)) := by gcongr;linarith
    _ = (G:ℝ)^2030 / G^5700 := by ring
    _ ≤ _ := by
      rw [unit,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
      exact power_le hg' (by decide)

theorem tail_small (hg : (10:ℝ) ≤ G)
    (hb : (b:ℝ) ≤ (G:ℝ)^721) (hi : (Fintype.card ι:ℝ) ≤ G)
    (ht : (gates s:ℝ) ≤ G)
    {ℓ : ℝ} (hl : 0 ≤ ℓ) (he : (G:ℝ)^5700 ≤ exp (ℓ/4))
    (hu : initialCost (s:=s) (b:=b) β R C c ℓ ≤ G)
    (hw : width (v:=v) (m:=m) (D:=D) a ≤ (G:ℝ)^104)
    (hs : (Fintype.card s.Leaf:ℝ) ≤ G) :
    tailCost (m:=m) (s:=s) (b:=b) β R a C c ℓ (G^3) (high G) ≤ unit G := by
  have hg' : (1:ℝ) ≤ G := by linarith
  unfold tailCost tariff SectorTap.fee
  apply exp_tail hg hl (by positivity) _ _ (by positivity) ht he
  · rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (absorb hg' (by decide) hi)
  have hi' : 0 ≤ log (ModO.repConstant β + 1) :=
    log_nonneg (le_add_of_nonneg_left (ModO.repConstant_nonneg _))
  have h₁ : startup (m:=m) (s:=s) (b:=b) β R a C c ℓ ≤ G + (G:ℝ)^104 := by
    unfold initialCost at hu
    unfold startup
    unfold width at hw
    linarith only [hi',hu,hw]
  have h₂ : Fintype.card s.Leaf * (G:ℝ)^3 ≤ (G:ℝ)^104 := absorb hg' (by decide) hs
  linarith only [h₁,h₂,power_le hg' (by decide : 1 ≤ 104),
    pow_le_pow_left₀ (by norm_num) hg 2,power_le hg' (by decide : 2 ≤ 104),
    absorb hg' (by decide : 104+1 ≤ 106) hg]

#print axioms tail_small
end ErdosWoods.Comparison.Orders.Tree.Tuning
