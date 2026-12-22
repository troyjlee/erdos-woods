import SelectedNullPacket

/-!
# Compatibility of the binary pulse with arbitrary dilations

Odd dilations preserve or exchange the two shifts according to χ.
Even dilations identify the two shifts modulo one, so they make no
contribution. This also handles the ramified prime in the convolution.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
namespace Twist

theorem dilation (m : ℕ) (x : ℝ) :
    primitive 1 (m*first x) - primitive 1 (m*other x) =
     chi m * (primitive 1 (first (m*x)) - primitive 1 (other (m*x))) := by
  rw [chi]
  split
  · next h =>
    have hm : m = 4*(m/4)+1 := by omega
    have he : (m:ℝ) = 4*↑(m/4:ℕ)+1 := by exact_mod_cast hm
    have h₁ : (m:ℝ)*first x = first (m*x) + ↑(3*↑(m/4:ℕ):ℤ) := by
      unfold first;norm_num only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat];linear_combination 3*he/4
    have h₂ : (m:ℝ)*other x = other (m*x) + ↑(↑(m/4:ℕ):ℤ) := by
      unfold other;norm_num only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat];linear_combination he/4
    rw [h₁,h₂,primitive_period,primitive_period,one_mul]
  split
  · next h =>
    have hm : m = 4*(m/4)+3 := by omega
    have he : (m:ℝ) = 4*↑(m/4:ℕ)+3 := by exact_mod_cast hm
    have h₁ : (m:ℝ)*first x = other (m*x) + ↑(3*↑(m/4:ℕ)+2:ℤ) := by
      unfold first other;norm_num only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat];linear_combination 3*he/4
    have h₂ : (m:ℝ)*other x = first (m*x) + ↑(↑(m/4:ℕ):ℤ) := by
      unfold first other;norm_num only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat];linear_combination he/4
    rw [h₁,h₂,primitive_period,primitive_period];ring
  have hm : m = 2*(m/2) := by omega
  have he : (m:ℝ) = 2*↑(m/2:ℕ) := by exact_mod_cast hm
  have h₁ : (m:ℝ)*first x = m*other x + ↑(↑(m/2:ℕ):ℤ) := by
    unfold first other;norm_num only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat];linear_combination he/2
  rw [h₁,primitive_period,sub_self,zero_mul]

variable (H : ℕ) [NeZero H]

theorem pulse_deriv {n m : ℕ} {z : ℝ} (hz : m*z ∈ band n) :
    HasDerivAt (waves (4*H) (4*H) (fun u => first (u/H)) (fun u => other (u/H)) m)
      (m * Mode.twisted.char m * (wave H n - 1/2)) z := by
  have hH := NeZero.pos H
  have hx := band_div hz H
  have h : HasDerivAt (fun u : ℝ => m*(u/H)) ((m:ℝ)/H) z := by
    convert ((hasDerivAt_id' z).div_const (H:ℝ)).const_mul (m:ℝ) using 1
    ring
  have e : (m:ℝ)*z/H = m*(z/H) := mul_div_assoc _ _ _
  rw [e] at hx
  have ha := (saw_deriv (band_fract_pos (first_band hx))).comp z
    ((h.add_const 3).div_const 4)
  have hb := (saw_deriv (band_fract_pos (other_band hx))).comp z
    ((h.add_const 1).div_const 4)
  have ht := ((ha.sub hb).const_mul (chi m)).const_mul (4*(H:ℝ))
  apply (ht.congr_of_eventuallyEq (f₁:=waves (4*H) (4*H) (fun u => first (u/H))
    (fun u => other (u/H)) m) ?_).congr_deriv
  · have hs := saw_eq hx
    change _ = (m:ℝ) * chi m * (pulse (n/H)-1/2)
    rw [← hs]
    field_simp
  exact .of_forall fun u => by
    rw [waves,← mul_sub,dilation];rfl

def packet : Packet .twisted (wave H) (fun M => H*(4*M)) where
  starts := wave_zero _
  ends := wave_period H
  grow := (cycles H).comp (cycles 4)
  bound := ⟨1,wave_abs H⟩
  mean := 1/2
  moment := ⟨0,by simp [Mode.pole]⟩
  P := waves (4*H) (4*H) (fun u => first (u/H)) (fun u => other (u/H))
  Q := logwaves (4*H) (4*H) (fun u => first (u/H)) (fun u => other (u/H))
  q := fun z => kummer (first (z/H)) - kummer (other (z/H))
  P_cont := waves_cont _ _ _ _ (by unfold first;fun_prop) (by unfold other;fun_prop)
  P_bound := waves_bound _ _ _ _
  Q_cont := logwaves_cont _ _ _ _ (by unfold first;fun_prop) (by unfold other;fun_prop)
  P_deriv := fun _ hz => pulse_deriv H hz
  Q_deriv := by
    intro n z hz
    have hH := NeZero.pos H
    have h := (hasDerivAt_id' z).div_const (H:ℝ)
    have hx := band_div hz H
    have ha := (kummer_deriv (band_fract_pos (first_band hx))).comp z
      ((h.add_const 3).div_const 4)
    have hb := (kummer_deriv (band_fract_pos (other_band hx))).comp z
      ((h.add_const 1).div_const 4)
    apply ((ha.const_mul (4*(H:ℝ))).sub (hb.const_mul (4*(H:ℝ)))).congr_deriv
    field_simp
  pairing := waves_sum _ _ _ _ (by unfold first;fun_prop) (by unfold other;fun_prop)
  tends := fun {_ _} hz => by
    simp only [Mode.pole,zero_mul,sub_zero,Mode.drift,
      show (1:ℝ)/2*(4*phi (1/4)) = 2*phi (1/4) by ring]
    exact direct_limit H hz

end Twist
end ErdosWoods.Comparison.Orders.Null
