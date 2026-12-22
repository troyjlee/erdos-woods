import SelectedNullColumn
import SelectedNullShifted

/-!
# Principal carries on the mesh

The normalized principal generators are n mod H, including the zero
at every full period. The two dilation terms (n and n/H) have opposite
linear growth. Each is evaluated before taking the difference.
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
variable {n : ℕ} {z : ℝ}

theorem band_floor (hz : z ∈ band n) : ⌊z⌋₊ = n :=
  (Nat.floor_eq_iff (band_pos hz).le).mpr
    ⟨hz.1.le,by simpa only [Nat.cast_add_one] using hz.2⟩

theorem band_div (hz : z ∈ band n) (H : ℕ) [NeZero H] : z/H ∈ band (n/H) := by
  have hH := NeZero.pos H
  constructor
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < H)]
    exact lt_of_le_of_lt (by exact_mod_cast Nat.div_mul_le_self n H) hz.1
  · rw [div_lt_iff₀ (by positivity : (0:ℝ) < H),mul_comm]
    exact lt_of_lt_of_le hz.2 (by exact_mod_cast Nat.lt_mul_div_succ n hH)

theorem band_fract (hz : z ∈ band n) : Int.fract z = z - n := by
  rw [Int.fract,← Int.natCast_floor_eq_floor (band_pos hz).le,Int.cast_natCast,band_floor hz]

theorem band_fract_pos (hz : z ∈ band n) : 0 < Int.fract z := by
  rw [band_fract hz];exact sub_pos.mpr hz.1

theorem log_hit {m z : ℝ} (hm : 0 < m) (h : m < z) :
    log m + log |1-z/m| = log (z-m) := by
  rw [abs_of_neg (sub_neg.mpr ((one_lt_div hm).mpr h)),neg_sub,
    ← log_mul hm.ne' (sub_pos.mpr ((one_lt_div hm).mpr h)).ne']
  congr 1;field_simp

namespace Scalar

variable (H : ℕ) [NeZero H]

def bias (H : ℕ) := ((H:ℝ)-1)/2

theorem carry_saw (hz : z ∈ band n) :
    carry H n = bias H + saw z - H * saw (z/H) := by
  have hH := NeZero.pos H
  rw [carry_sub,bias,saw,saw,band_fract hz,band_fract (band_div hz H)]
  field_simp
  ring

omit [NeZero H] in
theorem log_part {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (he : m ≠ z) :
    part .principal m z = log |m-z| - log (m+z) := by
  rw [part,Mode.sign,one_mul,log_abs,log_abs,
    show 1-z/m = (m-z)/m by field_simp, show 1+z/m = (m+z)/m by field_simp,
    log_div (sub_ne_zero.mpr he) hm.ne',log_div (by positivity) hm.ne']
  ring

omit [NeZero H] in
theorem factorial_hit (hz : z ∈ band n) :
    fac n + rows n (fun m => log |1-z/m|) = initialLogs z := by
  rw [← fac_rows,← rows_add,initialLogs,band_floor hz]
  exact rows_congr fun m hm h => log_hit (by positivity) ((band_lt hz m).mpr h)

theorem span_jump (N : ℕ) (g : ℕ → ℝ) :
    rows N (fun m => jumpAt (carry H) m * g m) =
      rows N g - H * rows (N/H) (fun i => g (H*i)) := by
  rw [← rows_jump]
  exact rows_congr fun m hm _ => by rw [jump_prev hm];rfl

theorem carry_hit (hz : z ∈ band n) :
    low .principal (carry H) n + hit (carry H) n z =
      initialLogs z - H * initialLogs (z/H) := by
  have hl : low .principal (carry H) n = price H n := by
    rw [low,← price_eq (le_refl n) H,sum_range_succ',rows]
    simp [Mode.char]
  rw [hl,price,hit,span_jump H n (fun m => log |1-z/m|),
    ← factorial_hit hz,← factorial_hit (band_div hz H)]
  simp only [Nat.cast_mul,← div_div]
  ring

def column (x : ℝ) (M : ℕ) :=
  rows M (fun j => part .principal j x)/2 - initialLogs x + x*log M

theorem column_eq (hz : z ∈ band n) (M : ℕ) :
    column z M = block z M/2 + log z/2 - (log (M+z)-log M)/2 := by
  have hs : rows M (fun j => part .principal j z) =
      (∑ j ∈ range M, (log |j+1-z| - log (j+z))) - (log (M+z)-log z) := by
    have ht := sum_range_sub (fun j : ℕ => log ((j:ℝ)+z)) M
    rw [Nat.cast_zero,zero_add] at ht
    rw [← ht,← sum_sub_distrib,rows]
    refine sum_congr rfl fun j _ => ?_
    rw [log_part (by positivity) (band_pos hz) (band_ne hz _),Nat.cast_add_one]
    ring
  rw [column,hs,block,Pairs.gap]
  ring

theorem column_limit (hz : z ∈ band n) :
    Tendsto (column z) atTop (𝓝 (value z + log z/2)) := by
  have h := (((block_limit (band_pos hz).le (band_fract_pos hz)).div_const 2).add_const
    (log z/2)).sub ((log_shift z).div_const 2)
  convert h.congr' (.of_forall fun M => (column_eq hz M).symm) using 2
  ring

theorem transform_eq (M : ℕ) (z : ℝ) :
    transform .principal (H*M) (carry H) z =
      rows (H*M) (fun j => part .principal j z) -
      H * rows M (fun j => part .principal j (z/H)) := by
  rw [transform,span_jump H _ (fun j => part .principal j z),
    Nat.mul_div_cancel_left M (NeZero.pos H)]
  simp only [part,Nat.cast_mul,← div_div]

theorem log_length_limit :
    Tendsto (fun M : ℕ => length (H*M) (carry H) - bias H * log (H*M:ℕ))
      atTop (𝓝 (bias H*(G-eulerMascheroniConstant) - H*log H/2)) := by
  have h := ((normal_limit H).div_const 2).add_const (bias H*G - H*log H/2)
  convert h.congr' (f₂:=fun M : ℕ => length (H*M) (carry H) - bias H * log (H*M:ℕ))
    ?_ using 2
  · rw [bias];ring
  filter_upwards [eventually_ge_atTop 1] with M hm
  rw [normal,bias,log_cycles H hm]
  change _ = Trace.length H M - _
  ring

theorem center_eq (hz : z ∈ band n) {M : ℕ} (hM : 1 ≤ M) :
    direct .principal (H*M) (carry H) n z - bias H * log (H*M:ℕ) =
      column z (H*M) - H*column (z/H) M - G*carry H n +
      (length (H*M) (carry H) - bias H*log (H*M:ℕ)) +
      (mass (H*M) (carry H) - log H)*z := by
  have hH := NeZero.pos H
  rw [direct,Mode.disc,Mode.pole,← sub_add_eq_sub_sub,carry_hit H hz,
    transform_eq,column,column,log_cycles H hM]
  field_simp
  ring

theorem direct_limit (hz : z ∈ band n) :
    Tendsto (fun M : ℕ => direct .principal (H*M) (carry H) n z - bias H*log (H*M:ℕ))
      atTop (𝓝 (kummer z - H*kummer (z/H) - bias H*(log z + eulerMascheroniConstant))) := by
  have hm : Tendsto (fun M : ℕ => mass (H*M) (carry H) - log H) atTop (𝓝 0) := by
    have ht := (mass_limit H).sub_const (log H)
    rw [sub_self] at ht
    refine ht.congr' (.of_forall fun M => ?_)
    rw [← mass_eq]
    rfl
  have ht := (((((column_limit hz).comp (cycles H)).sub
    ((column_limit (band_div hz H)).const_mul (H:ℝ))).sub_const
      (G * carry H n)).add (log_length_limit H)).add (hm.mul_const z)
  rw [show value z + log z/2 - H*(value (z/H)+log (z/H)/2) - G*carry H n +
    (bias H*(G-eulerMascheroniConstant)-H*log H/2) + 0*z =
      kummer z - H*kummer (z/H) - bias H*(log z + eulerMascheroniConstant) by
        rw [value,value,carry_saw H hz,log_div (band_pos hz).ne' (NeZero.ne _),bias]
        ring] at ht
  exact ht.congr' ((eventually_ge_atTop 1).mono fun M hm => (center_eq H hz hm).symm)

end Scalar
end ErdosWoods.Comparison.Orders.Null
