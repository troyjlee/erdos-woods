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
    (hc : 168 ≤ C) (hu : C ≤ 1141) (wide : 220000*C ≤ 69*H)
    (small : (512 * r^86)^C ≤ 2^j) (sum : j+l*86*C = H*3) (ha : 810102 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Rule.paper_charge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 65536 ≤ r*2^l := le_trans (by decide +kernel : 65536 ≤ scale) g.enough
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionAt hc sizes hq prec
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

theorem heightTight (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 168 ≤ C) (hu : C ≤ 1141) (wide : 220000*C ≤ 69*H)
    (small : (512 * r^60)^C ≤ 2^j) (sum : j+l*60*C = H*3) (ha : 810102 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Rule.paper_charge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 65536 ≤ r*2^l := le_trans (by decide +kernel : 65536 ≤ scale) g.enough
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionSharp hc sizes hq prec
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

theorem heightSharp (g : Geometry s F m (r*2^l)) (below : r*2^l ≤ Rule.R)
    (hc : 168 ≤ C) (hu : C ≤ 1141) (wide : 220000*C ≤ 69*H)
    (small : (512 * r^74)^C ≤ 2^j) (sum : j+l*74*C = H*3) (ha : 810102 ≤ H) :
    Threshold.Estimate ((2:ℝ)^(H-2)) := by
  have charge := (Nat.pow_le_pow_left below 12).trans Rule.paper_charge
  refine Balance.sharp ?_ charge ha
  intro J hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj
  obtain ⟨t,sizes,prec⟩ := Balance.chooseHeight (by omega : 0 < C) hu wide small sum hj
  have hq : 65536 ≤ r*2^l := le_trans (by decide +kernel : 65536 ≤ scale) g.enough
  have q1 : (1:ℝ) ≤ (↑(r*2^l:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r*2^l by omega)
  obtain ⟨A,d,K,h,hQ,rfl⟩ := Cutoff.solutionSharp hc sizes hq
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (by decide : 60 ≤ 74))
      (by norm_num : (0:ℝ) ≤ 512)).trans prec)
  have new : Geometry s F m K.Q := hQ.symm ▸ g
  simpa only [hQ] using atFrame new h

#print axioms heightSharp
end ErdosWoods.Three.MeanScale
