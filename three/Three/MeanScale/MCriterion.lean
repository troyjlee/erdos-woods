import Three.MeanScale.MCost
import Three.Balance.Calculation

/-! # Height criterion for the improved arithmetic precision -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.MeanScale
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Threshold
open Bridge (scale)
open Arithmetic (Bounded adjusted initial)
open Charts (graph)
open Rule (capacity table start)
variable {s : Volume.Scale} {F J ε : ℝ} {m Q D : ℕ}

variable {C r l j H : ℕ}

theorem height (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 124 ≤ C) (hu : C ≤ 1141) (wide : 160000*C ≤ 69*H)
    (small : (512 * r^86)^C ≤ 2^j) (sum : j+l*86*C = H*3) (ha : 11622 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Refine.smallPaperCharge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ r*2^l := le_trans (by decide +kernel : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ scale) g.enough
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionAt hc sizes hq below prec
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

theorem heightTight (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 124 ≤ C) (hu : C ≤ 1141) (wide : 160000*C ≤ 69*H)
    (small : (512 * r^34)^C ≤ 2^j) (sum : j+l*34*C = H*3) (ha : 11622 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Refine.smallPaperCharge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ r*2^l := le_trans (by decide +kernel : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ scale) g.enough
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionSharp hc sizes hq below prec
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

theorem heightSharp (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 124 ≤ C) (hu : C ≤ 1141) (wide : 160000*C ≤ 69*H)
    (small : (512 * r^74)^C ≤ 2^j) (sum : j+l*74*C = H*3) (ha : 11622 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Refine.smallPaperCharge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ r*2^l := le_trans (by decide +kernel : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ scale) g.enough
  have q1 : (1:ℝ) ≤ (↑(r*2^l:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r*2^l by omega)
  have q2 : (512:ℝ) ≤ (↑(r*2^l:ℕ):ℝ)^2 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast hq : (3450873173395281893717377931138512726225554486085193277581262111899648:ℝ) ≤ (↑(r*2^l:ℕ):ℝ)) 2)
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionSharp hc sizes hq below
    (by
      have q0 := zero_le_one.trans q1
      refine le_trans ?_ prec
      calc
        _ ≤ (↑(r*2^l:ℕ):ℝ)^2 * (↑(r*2^l:ℕ):ℝ)^34 := mul_le_mul_of_nonneg_right q2 (pow_nonneg q0 _)
        _ ≤ _ := by
          rw [← pow_add]
          exact (pow_le_pow_right₀ q1 (by decide : 2+34 ≤ 74)).trans
            (le_mul_of_one_le_left (pow_nonneg q0 74) (by norm_num : (1:ℝ) ≤ (↑(512:ℕ):ℝ))))
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

#print axioms heightSharp
end ErdosWoods.Three.MeanScale
