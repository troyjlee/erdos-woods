import Three.Window.Cost
import Three.Balance.Calculation

/-! # Height criterion for the improved arithmetic precision -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Bridge (scale)
variable {s : Volume.Scale} {F J ε : ℝ} {m Q D : ℕ}

variable {C r l j H : ℕ}

theorem height (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 149 ≤ C) (hu : C ≤ 1141) (wide : 160000*C ≤ 69*H)
    (small : (1073741824 * r^33)^C ≤ 2^j) (sum : j+l*33*C = H*3) (ha : 11622 ≤ H) :
    Threshold.Estimate ((2:ℝ)^H) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Refine.smallPaperCharge
  refine sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ r*2^l := le_trans (by decide +kernel : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ scale) g.enough
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionExact hc sizes hq below prec
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

#print axioms height
end ErdosWoods.Three.Window
