module

public import Grid.Comparison.SixIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The triangular charge of a spectral band

The two sides meet at six times the odd order of the slot. Their
weighted integrals give exactly the endpoint expression `charge`.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set

def pivot (i : ℕ) (z : ℝ) : ℝ := min (z/12) (2*(i:ℝ)+1-z/12)

theorem continuous_pivot (i : ℕ) : Continuous (pivot i) := by
  unfold pivot
  fun_prop

theorem pivot_left {i : ℕ} {z : ℝ} (h : z ≤ 6*(2*(i:ℝ)+1)) : pivot i z = z/12 :=
  min_eq_left (by linarith)

theorem pivot_right {i : ℕ} {z : ℝ} (h : 6*(2*(i:ℝ)+1) ≤ z) :
    pivot i z = 2*(i:ℝ)+1-z/12 :=
  min_eq_right (by linarith)

theorem weightIntegral_pivot_real (i : ℕ) {a b : ℝ}
    (ha : 0 < a) (hl : a ≤ 6*(2*(i:ℝ)+1)) (hr : 6*(2*(i:ℝ)+1) ≤ b) :
    weightIntegral (pivot i) a b =
      (2*(i:ℝ)+1)*(1/(6*(2*(i:ℝ)+1))-1/b) + log ((6*(2*(i:ℝ)+1))^2/(a*b))/12 := by
  let c := 6*(2*(i:ℝ)+1)
  have hc : 0 < c := ha.trans_le hl
  have hb := hc.trans_le hr
  have left : weightIntegral (pivot i) a c =
      weightIntegral (fun z => 0 + (1/12)*z) a c := by
    apply weightIntegral_congr hl
    intro z hz
    rw [pivot_left hz.2]
    ring
  have right : weightIntegral (pivot i) c b =
      weightIntegral (fun z => 2*(i:ℝ)+1 + (-1/12)*z) c b := by
    apply weightIntegral_congr hr
    intro z hz
    rw [pivot_right hz.1]
    ring
  rw [weightIntegral_split (continuous_pivot i) ha hl hr, left, right,
    weightIntegral_affine ha hl, weightIntegral_affine hc hr,
    log_div hc.ne' ha.ne', log_div hb.ne' hc.ne',
    log_div (pow_pos hc 2).ne' (mul_pos ha hb).ne', log_mul ha.ne' hb.ne', log_pow]
  dsimp only [c]
  ring

theorem weightIntegral_pivot (i : ℕ) {a b : ℚ}
    (ha : 0 < a) (hl : a ≤ 6*(2*(i:ℚ)+1)) (hr : 6*(2*(i:ℚ)+1) ≤ b) :
    weightIntegral (pivot i) a b = charge i a b := by
  unfold charge chargePart centerRatio vol
  push_cast
  exact weightIntegral_pivot_real i (by exact_mod_cast ha) (by exact_mod_cast hl)
    (by exact_mod_cast hr)

theorem Size.width_real (s : Size) : 0 < (s.width:ℝ) ∧ (s.width:ℝ) < 6 := by
  obtain ⟨lo,hi⟩ := s.width_bounds
  exact ⟨by exact_mod_cast (by linarith : 0 < s.width),
    by exact_mod_cast (by linarith : s.width < 6)⟩

theorem Slot.weight_pivot {s : Size} {x : Slot} (hx : x ∈ s.slots) :
    weightIntegral (pivot x.i) x.a x.b = charge x.i x.a x.b := by
  obtain ⟨ha,hl,hr⟩ := Slot.edges hx
  unfold Slot.order at hl hr
  exact weightIntegral_pivot x.i (by exact_mod_cast ha)
    (by exact_mod_cast hl.le) (by exact_mod_cast hr.le)

theorem extra_pivot (s : Size) :
    weightIntegral (pivot 0) (6-s.width) (6+s.width) = charge 0 (6-s.width) (6+s.width) := by
  obtain ⟨lo,hi⟩ := s.width_bounds
  have h := weightIntegral_pivot 0 (a := 6-s.width) (b := 6+s.width)
    (by linarith) (by norm_num; linarith) (by norm_num; linarith)
  simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat] using h

theorem extra_mass (s : Size) (r : ℝ) :
    weightIntegral (fun _ => r) (6-s.width) (6+s.width) = r*(mass2 s:ℝ) := by
  obtain ⟨lo,hi⟩ := s.width_real
  rw [weightIntegral_const (by linarith) (by linarith)]
  unfold mass2 vol
  push_cast
  rfl

end ErdosWoods.Comparison.Four.Spectral
