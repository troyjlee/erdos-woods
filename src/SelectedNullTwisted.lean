import SelectedNullPulse

/-!
# The two shifted logarithms of the fourth-root pulse

Taking a block difference on the odd progressions cancels the
logarithmic divergence. The factor four in the progression spacing
contributes exactly the conductor cost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Trace.Pairs
namespace Twist

variable {n : ℕ} {z : ℝ} (H : ℕ) [NeZero H]

theorem split_hit (hz : z ∈ band n) :
    rows n (fun j => chi j * log (z-j)) =
      pulse n*log 4 + initialLogs (first z) - initialLogs (other z) := by
  rw [decompose n (fun j => log (z-j)),pulse_count,initialLogs,initialLogs,
    band_floor (first_band hz),band_floor (other_band hz)]
  have he (s r : ℕ) (hs : (s:ℝ)+r=4) (y : ℝ) (hy : y = (z+s)/4)
      (hy' : y ∈ band ((n+s)/4)) :
      (∑ j ∈ range ((n+s)/4), log (z-↑(4*j+r:ℕ))) =
      ↑((n+s)/4:ℕ)*log 4 + rows ((n+s)/4) (fun j => log (y-j)) := by
    rw [← rows_const,← rows_add,rows]
    refine sum_congr rfl fun i hi => ?_
    have hp : (↑(i+1:ℕ):ℝ) < y := (band_lt hy' _).mpr (mem_range.mp hi)
    rw [← log_mul (by norm_num : (4:ℝ) ≠ 0) (sub_pos.mpr hp).ne']
    congr 1;push_cast;linarith
  rw [he 3 1 (by norm_num) _ (by simp [first]) (first_band hz),
    he 1 3 (by norm_num) _ (by simp [other]) (other_band hz)]
  ring

def term (j : ℕ) (x : ℝ) := log |j+1-x| - log (j+x)

theorem quarter_log {a : ℝ} (h : a ≠ 0) : log (a/4) = log a - log 4 :=
  log_div h (by norm_num)

theorem split_term (hz : z ∈ band n) (j : ℕ) :
    part .twisted (↑(4*j+1:ℕ)) z - part .twisted (↑(4*j+3:ℕ)) z =
      term j (first z) - term j (other z) - term j (3/4) + term j (1/4) := by
  have hp := band_pos hz
  let m : ℝ := ↑(4*j+1:ℕ)
  let r : ℝ := ↑(4*j+3:ℕ)
  have hm : 0 < m := by unfold m;positivity
  have hr : 0 < r := by unfold r;positivity
  have em : m ≠ z := band_ne hz _
  have er : r ≠ z := band_ne hz _
  have ht (u : ℝ) (hu : 0 < u) (he : u ≠ z) :
      part .twisted u z = log (u-z) + log (u+z) - 2*log u := by
    rw [part,Mode.sign,log_abs,show 1-z/u = (u-z)/u by field_simp,
      show 1+z/u = (u+z)/u by field_simp,log_div (sub_ne_zero.mpr he) hu.ne',
      log_div (by positivity) hu.ne'];ring
  rw [ht _ hm em,ht _ hr er]
  simp only [term,log_abs]
  have e₁ : (j:ℝ)+1-first z = (m-z)/4 := by unfold m first;push_cast;ring
  have e₂ : (j:ℝ)+1-other z = (r-z)/4 := by unfold r other;push_cast;ring
  have e₃ : (j:ℝ)+first z = (r+z)/4 := by unfold r first;push_cast;ring
  have e₄ : (j:ℝ)+other z = (m+z)/4 := by unfold m other;push_cast;ring
  rw [e₁,e₂,e₃,e₄,show (j:ℝ)+1-3/4=m/4 by unfold m;push_cast;ring,
    show (j:ℝ)+1-1/4=r/4 by unfold r;push_cast;ring,
    show (j:ℝ)+3/4=r/4 by unfold r;push_cast;ring,
    show (j:ℝ)+1/4=m/4 by unfold m;push_cast;ring,
    quarter_log (sub_ne_zero.mpr em),quarter_log (sub_ne_zero.mpr er),
    quarter_log (add_pos hr hp).ne',quarter_log (add_pos hm hp).ne',
    quarter_log hm.ne',quarter_log hr.ne']
  ring

theorem wave_part (M : ℕ) (hz : z ∈ band n) :
    transform .twisted (H*(4*M)) (wave H) z =
     ∑ j ∈ range M, (term j (first (z/H)) - term j (other (z/H)) -
       term j (3/4) + term j (1/4)) := by
  rw [transform,wave_sum H _ (fun m => part .twisted m z),Nat.mul_div_cancel_left _ (NeZero.pos H)]
  simp only [Nat.cast_mul,part,← div_div]
  change rows (4*M) (fun j => chi j * part .twisted j (z/H)) = _
  rw [decompose (4*M) (fun j => part .twisted j (z/H)),show (4*M+3)/4=M by omega,
    show (4*M+1)/4=M by omega,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => split_term (band_div hz H) j

theorem direct_eq (M : ℕ) (hz : z ∈ band n) :
    direct .twisted (H*(4*M)) (wave H) n z =
      (block (first (z/H)) M - block (other (z/H)) M - block (3/4) M + block (1/4) M) / 2 -
      G*pulse (n/H) := by
  have h₁ : initialLogs (3/4) = 0 := by
    simp [initialLogs,Nat.floor_eq_zero.mpr (by norm_num : (3:ℝ)/4 < 1)]
  have h₂ : initialLogs (1/4) = 0 := by
    rw [initialLogs,Nat.floor_eq_zero.mpr (by norm_num : (1:ℝ)/4 < 1),rows_zero]
  rw [direct,Mode.disc,Mode.pole,zero_mul,add_zero,← sub_add_eq_sub_sub,
    wave_hit H hz,split_hit (band_div hz H),wave_part H M hz]
  simp only [block,h₁,h₂,term,wave,sum_add_distrib,sum_sub_distrib,gap,first,other]
  ring

theorem quarter_neg : phi (3/4) = -phi (1/4) := by
  have he (M : ℕ) : lag (3/4) M = -lag (1/4) M := by
    simp only [lag,show ∀ n : ℝ, n+1-3/4 = n+1/4 from fun n => by ring,
      show ∀ n : ℝ, n+1-1/4 = n+3/4 from fun n => by ring,gap,sum_sub_distrib]
    ring
  have ht := lag_phi (3/4) (by constructor <;> norm_num)
  have h := tendsto_nhds_unique ht
    ((lag_phi (1/4) (by constructor <;> norm_num)).neg.congr'
      (.of_forall fun M => (he M).symm))
  rw [gap,gap] at h
  linarith

theorem direct_limit (hz : z ∈ band n) :
    Tendsto (fun M => direct .twisted (H*(4*M)) (wave H) n z) atTop
      (𝓝 (kummer (first (z/H)) - kummer (other (z/H)) + 2*phi (1/4))) := by
  have h₁ := first_band (band_div hz H)
  have h₂ := other_band (band_div hz H)
  have ha := block_limit (band_pos h₁).le (band_fract_pos h₁)
  have hb := block_limit (band_pos h₂).le (band_fract_pos h₂)
  have hm : (3:ℝ)/4 ∈ band 0 := by simp [band];norm_num
  have hn : (1:ℝ)/4 ∈ band 0 := by norm_num [band]
  have hc := block_limit (band_pos hm).le (band_fract_pos hm)
  have hd := block_limit (band_pos hn).le (band_fract_pos hn)
  have ht := ((((ha.sub hb).sub hc).add hd).div_const 2).sub_const (G*pulse (n/H))
  convert ht.congr' (.of_forall fun M => (direct_eq H M hz).symm) using 2
  have he : kummer (3/4) = -phi (1/4) := by
    rw [kummer,band_fract hm,Nat.cast_zero,sub_zero,quarter_neg]
  have hf : kummer (1/4) = phi (1/4) := by rw [kummer,band_fract hn,Nat.cast_zero,sub_zero]
  have hg : saw (3/4) - saw (1/4) = -1/2 := by
    rw [saw,saw,band_fract hm,band_fract hn,Nat.cast_zero];ring
  simp only [value,he,hf]
  linear_combination G * hg - G * saw_eq (band_div hz H)

end Twist
end ErdosWoods.Comparison.Orders.Null
