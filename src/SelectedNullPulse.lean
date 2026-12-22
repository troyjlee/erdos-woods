import SelectedNullScalar
import SelectedNullDirichlet

/-!
# Fourth-root pulses and their arithmetic contacts

The difference of the two side orders has jumps χ on one dilation
of the odd integers. The lower contact then contributes a logarithm
weighted by that same character.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.vonMangoldt

namespace Twist

def first (x : ℝ) := (x+3)/4
def other (x : ℝ) := (x+1)/4
def wave (H n : ℕ) := pulse (n/H)

variable {n : ℕ} {z : ℝ} (H : ℕ) [NeZero H]

omit [NeZero H] in
theorem wave_zero : wave H 0 = 0 := by simp [wave]

theorem wave_period (M : ℕ) : wave H (H*(4*M)) = 0 := by
  rw [wave,Nat.mul_div_cancel_left _ (NeZero.pos H)]
  simp [pulse]

omit [NeZero H] in
theorem wave_abs (n : ℕ) : |wave H n| ≤ 1 := by
  rw [wave,abs_of_nonneg (pulse_bdd _).1];exact (pulse_bdd _).2

theorem band_add (hz : z ∈ band n) (s : ℕ) : z+s ∈ band (n+s) := by
  have := hz.1
  have hh := hz.2
  unfold band
  rw [Set.mem_Ioo]
  push_cast at *
  constructor <;> linarith

theorem first_band (hz : z ∈ band n) : first z ∈ band ((n+3)/4) := by
  simpa only [first,Nat.cast_ofNat] using band_div (band_add hz 3) 4

theorem other_band (hz : z ∈ band n) : other z ∈ band ((n+1)/4) := by
  simpa only [other,Nat.cast_one,Nat.cast_ofNat] using band_div (band_add hz 1) 4

theorem pulse_count (n : ℕ) :
    pulse n = (↑((n+3)/4:ℕ):ℝ) - ↑((n+1)/4:ℕ) := by
  rw [pulse]
  split
  · rw [show (n+3)/4 = (n+1)/4 + 1 by omega];push_cast;ring
  rw [show (n+3)/4 = (n+1)/4 by omega,sub_self]

theorem saw_eq (hz : z ∈ band n) :
    saw (first z) - saw (other z) = pulse n - 1/2 := by
  rw [saw,saw,band_fract (first_band hz),band_fract (other_band hz),pulse_count,first,other]
  ring

theorem decompose (n : ℕ) (F : ℕ → ℝ) :
    rows n (fun j => chi j * F j) =
      (∑ j ∈ range ((n+3)/4), F (4*j+1)) - (∑ j ∈ range ((n+1)/4), F (4*j+3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rows_succ,ih,chi]
    split
    · rw [show (n+1+3)/4 = (n+3)/4+1 by omega,
        show (n+1+1)/4=(n+1)/4 by omega,Finset.sum_range_succ,show 4*((n+3)/4)+1 = n+1 by omega]
      ring
    split
    · rw [show (n+1+3)/4 = (n+3)/4 by omega,
        show (n+1+1)/4=(n+1)/4+1 by omega,Finset.sum_range_succ _ ((n+1)/4),
        show 4*((n+1)/4)+3 = n+1 by omega]
      ring
    rw [show (n+1+3)/4=(n+3)/4 by omega,show (n+1+1)/4=(n+1)/4 by omega]
    ring

theorem wave_sum (N : ℕ) (F : ℕ → ℝ) :
    rows N (fun n => jumpAt (wave H) n * F n) =
      rows (N/H) (fun j => chi j * F (H*j)) := by
  have e (n : ℕ) (hn : 1 ≤ n) : jumpAt (wave H) n * F n =
      if H ∣ n then chi (n/H) * F n else 0 := by
    rcases n with (_|n)
    · omega
    rw [jumpAt,wave,wave,Nat.add_sub_cancel,Nat.succ_div]
    split
    · rw [chi_sub (Nat.succ_pos _),Nat.succ_sub_one]
    simp
  rw [rows_congr (N:=N) (fun n hn _ => e n hn),rows_mult H N (fun n => chi (n/H)*F n)]
  simp only [Nat.mul_div_cancel_left _ (NeZero.pos H)]

omit [NeZero H] in
theorem pulse_low (n : ℕ) :
    low .twisted (wave H) n = rows (n/H) (fun j => chi j * log j) := by
  have hc : conv (fun q => Λ q * chi q) chi = fun j => chi j * log j := by
    ext j
    rw [conv,← ArithmeticFunction.vonMangoldt_sum,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mul_assoc,← chi_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1,mul_comm]
  rw [← hc,rows_conv]
  have h₀ : pulse 0 = 0 := rfl
  have he : low .twisted (wave H) n = low .twisted pulse (n/H) := by
    rw [low,← low_extend .twisted h₀ (Nat.div_le_self n H)]
    refine rows_congr fun q _ _ => ?_
    rw [wave,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm q]
  rw [he,low]
  simp only [chi_rows]
  rfl

theorem wave_hit (hz : z ∈ band n) :
    low .twisted (wave H) n + hit (wave H) n z =
      rows (n/H) (fun j => chi j * log (z/H-j)) := by
  rw [pulse_low,hit,wave_sum H n (fun m => log |1-z/m|),← rows_add]
  refine rows_congr fun j hj hj' => ?_
  rw [Nat.cast_mul,← div_div,← mul_add,log_hit (by positivity) ((band_lt (band_div hz H) j).mpr hj')]

end Twist
end ErdosWoods.Comparison.Orders.Null
