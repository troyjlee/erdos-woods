import OrdersClockRange

/-! # Number of occupied addresses and total length of individual tracks -/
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


variable [IsGalois ℚ K] {V : Palette D M A (tolerance G)} (hV : Tile V)
include hV

theorem Tile.count (hg : (10:ℝ) ≤ G) (hl : (Fintype.card s.Leaf:ℝ) ≤ G)
    (he : (finrank ℚ K:ℝ) ≤ G) (hc : (Fintype.card ι:ℝ) ≤ G)
    (hd : 1/log 2 ≤ (G:ℝ)) :
    (Fintype.card (V.Index G (G^2)):ℝ) ≤ (G:ℝ)^7 := by
  have hg' : (1:ℝ) ≤ G := by linarith
  have hg₂ : (G:ℝ) ≤ G^2 := by simpa using power_le hg' (by decide : 1 ≤ 2)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hs := hV.small (Fin.last k)
  have hv := V.clock.level_pos (Fin.last k)
  have hb : V.clock.level (Fin.last k)/log 2 ≤ (G:ℝ)^2 := by
    rw [div_eq_mul_one_div,pow_two]
    gcongr
  refine le_trans V.total_bound ?_
  rw [Nat.cast_pow]
  calc
    _ ≤ (G:ℝ) * (G*(G*((G:ℝ)^2*G)) + G*(G*(G+G^2))) := by
      gcongr
    _ = (G:ℝ)^6 + G^4 + G^5 := by ring
    _ ≤ _ := by
      have h4 := power_le hg' (by decide : 4 ≤ 6)
      have h5 := power_le hg' (by decide : 5 ≤ 6)
      linarith only [h4,h5,absorb hg' (by decide : 6+1 ≤ 7)
        (show (3:ℝ) ≤ G by linarith)]

omit [IsGalois ℚ K] in
theorem Tile.runs (hg : (3:ℝ) ≤ G) (hk : (k:ℝ) ≤ G)
    (l : Track G (G^2) k) (hl : l.legal) :
    (l.length:ℝ)*(V.clock.level (Fin.last k) + M.high + k*tolerance G) ≤ (G:ℝ)^3 := by
  have h := hV.mesh
  have hg' : 1 ≤ G := by exact_mod_cast (by linarith : (1:ℝ) ≤ G)
  have h0 : 0 ≤ tolerance G := by unfold tolerance;positivity
  have h₁ := h.level
  have h₂ := h.high
  have h₃ := tolerance_le hg'
  have h₄ := Track.size hl
  have : 0 ≤ V.clock.level (Fin.last k) := (V.clock.level_pos _).le
  have := M.pos
  calc
    _ ≤ (G:ℝ) * (G + G + G * (1:ℝ)) := by
      gcongr
    _ = 3*(G:ℝ)^2 := by ring
    _ ≤ _ := absorb (by linarith) (by decide) hg

#print axioms Tile.count
end ErdosWoods.Comparison.Orders.Tree.Tuning
