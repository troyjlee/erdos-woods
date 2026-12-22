import SelectedNullDrift

/-!
# A summable cell envelope

All estimates hold uniformly inside the open cell, including at
points approaching either endpoint as the truncation varies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

namespace Packet

variable {k : Mode} {f : ℕ → ℝ} {cut : ℕ → ℕ} (P : Packet k f cut)
  {i j n : ℕ} {z C : ℝ}

def trend (j : ℕ) := k.pole * (length (cut j) f - P.mean * log (cut j))
def offset (j n : ℕ) (z : ℝ) :=
  direct k (cut j) f n z - k.pole * P.mean * log (cut j)
def over (j n : ℕ) (z : ℝ) :=
  direct k (cut j) f n z - P.mean * primeMean k ⌊(cut j:ℝ)/z⌋₊ - P.q z

theorem diff_estimate (hf : ∀ m, |f m| ≤ C) (hC : 0 ≤ C)
    (hij : cut i ≤ cut j) (hn : n < cut i) (hz : z ∈ band n) :
    |P.offset j n z - P.offset i n z| ≤
      |P.trend j - P.trend i| + C * loggap k (z / ↑(cut i+1:ℕ)) / 2 +
        C * (z / ↑(cut i+1:ℕ)) := by
  have hp := band_pos hz
  have he := hz.2.trans_le (show (↑(n+1:ℕ):ℝ) ≤ ↑(cut i+1:ℕ) by
    exact_mod_cast Nat.succ_le_succ hn.le)
  have ha := transform_tail k hij P.starts (P.ends i) (P.ends j) hC hf hp he
  have hb := mass_tail hij hC hf
  have hl : |k.pole*(mass (cut j) f - mass (cut i) f)*z| ≤ C * (z / ↑(cut i+1:ℕ)) := by
    rw [abs_mul,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      k.pole_abs).trans hb) hp.le).trans (le_of_eq ?_)
    ring
  rw [show P.offset j n z - P.offset i n z = P.trend j - P.trend i +
      (transform k (cut j) f z - transform k (cut i) f z)/2 +
      k.pole*(mass (cut j) f - mass (cut i) f)*z by unfold offset trend direct;ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add_right ?_ _)) hl)
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact div_le_div_of_nonneg_right ha (by norm_num)

theorem over_estimate (hf : ∀ m, |f m| ≤ C) (hC : 0 ≤ C)
    {c : ℝ} (hc : Tendsto P.trend atTop (𝓝 c))
    (hn : n < cut i) (hz : z ∈ band n) :
    |P.over i n z| ≤
      |c - P.trend i| + C * loggap k (z / ↑(cut i+1:ℕ)) / 2 +
        C * (z / ↑(cut i+1:ℕ)) + |P.mean| * |defect k (cut i / z)| := by
  have ht : Tendsto (fun j => |P.offset j n z - P.offset i n z|) atTop
      (𝓝 |P.q z + P.mean*k.drift z - P.offset i n z|) :=
    ((P.tends hz).sub_const _).abs
  have hw := ((((hc.sub_const (P.trend i)).abs).add_const
    (C * loggap k (z / ↑(cut i+1:ℕ)) / 2)).add_const (C * (z / ↑(cut i+1:ℕ))))
  have h := le_of_tendsto_of_tendsto ht hw
    ((P.grow.eventually (eventually_ge_atTop (cut i))).mono fun j hij =>
      P.diff_estimate hf hC hij hn hz)
  have hi : 0 < cut i := by omega
  rw [show P.over i n z = -(P.q z + P.mean*k.drift z - P.offset i n z) -
      P.mean*defect k (cut i/z) by rw [over,offset,defect_center k (band_pos hz) hi];ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul]
  exact add_le_add_left h _

omit P in
theorem quotient_small {cut : ℕ → ℕ} (hc : Tendsto cut atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ i, r i ∈ band n) :
    Tendsto (fun i => r i / ↑(cut i+1:ℕ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => cut i + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hc
  refine squeeze_zero' (.of_forall fun i => div_nonneg (band_pos (hr i)).le (Nat.cast_nonneg _))
    (.of_forall fun i => div_le_div_of_nonneg_right (hr i).2.le (Nat.cast_nonneg _))
      ((const_over (↑(n+1:ℕ):ℝ)).comp ht)

theorem over_limit {r : ℕ → ℝ} (hr : ∀ i, r i ∈ band n) :
    Tendsto (fun i => P.over i n (r i)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := P.bound
  obtain ⟨c,hc⟩ := P.moment
  change Tendsto P.trend atTop (𝓝 c) at hc
  have hd := quotient_small P.grow hr
  have hg : Tendsto (loggap k) (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt (loggap k) 0 := by unfold loggap;fun_prop (disch:=norm_num)
    simpa [loggap] using ht.tendsto
  have hm : Tendsto (fun i => (cut i:ℝ) / r i) atTop atTop := by
    have ht := (tendsto_natCast_atTop_atTop.comp P.grow).atTop_div_const
      (by positivity : 0 < (↑(n+1:ℕ):ℝ))
    exact tendsto_atTop_mono (fun i => div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (band_pos (hr i)) (hr i).2.le) ht
  have ht := (((hc.const_sub c).abs.add (((hg.comp hd).const_mul C).div_const 2)).add
    (hd.const_mul C)).add (((defect_limit k).comp hm).abs.const_mul |P.mean|)
  simp only [sub_self,abs_zero,mul_zero,zero_div,add_zero] at ht
  exact limit_zero ht ((P.grow.eventually (eventually_gt_atTop n)).mono fun i hi =>
    P.over_estimate hC ((abs_nonneg _).trans (hC 0)) hc hi (hr _))

theorem over_envelope :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
      ∀ (i n : ℕ) (z : ℝ), 0 < n → n < cut i → z ∈ band n → |P.over i n z|/z^2 ≤ B n := by
  obtain ⟨C,hC⟩ := P.bound
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨c,ht⟩ := P.moment
  change Tendsto P.trend atTop (𝓝 c) at ht
  obtain ⟨A,hA⟩ := (ht.const_sub c).abs.bddAbove_range
  obtain ⟨D,hd,hD⟩ := defect_bounded k
  let F := |A| + C*log 3 + C + |P.mean| *D
  have hf : 0 ≤ F := by unfold F;have := log_nonneg (by norm_num : (1:ℝ) ≤ 3);positivity
  refine ⟨fun n => F * (1/(n:ℝ)^2) + C * (|Sine.logs n| / (n:ℝ)^2),
    ((summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left F).add (logs_square.mul_left C),
    fun n => by positivity,fun i m t hm hi hz => ?_⟩
  dsimp only
  rw [show F * (1/(m:ℝ)^2) + C * (|Sine.logs m|/(m:ℝ)^2) =
      (F + C * log m)/(m:ℝ)^2 by rw [Sine.logs,abs_of_nonneg (log_natCast_nonneg _)];ring]
  have hp := band_pos hz
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : log ((m:ℝ)+2) ≤ log m + log 3 := by
    rw [← log_mul (by positivity : (m:ℝ) ≠ 0) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have h₂ : t ≤ (cut i:ℝ) := hz.2.le.trans (by exact_mod_cast hi)
  have h₃ := hD ((cut i:ℝ)/t) ((one_le_div hp).mpr h₂)
  have h₄ := loggap_bound k hz hi
  have h₅ : t / (↑(cut i+1:ℕ):ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (h₂.trans (by exact_mod_cast Nat.le_succ _))
  have h₆ : |c - P.trend i| ≤ |A| := (hA (Set.mem_range_self i)).trans (le_abs_self _)
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < (m:ℝ)^2)
    (pow_le_pow_left₀ (by positivity) hz.1.le 2)).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (P.over_estimate hC hc ht hi hz).trans ?_
  unfold F
  linear_combination h₆ + C*h₄/2 + C*h₁ + C*h₅ + |P.mean| *h₃

end Packet
end ErdosWoods.Comparison.Orders.Null
