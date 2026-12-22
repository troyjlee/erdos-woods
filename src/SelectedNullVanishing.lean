import SelectedNullSummation
import SelectedNullOrbit

/-!
# Vanishing against bounded tests

A moving mean-value point in each cell is sufficient for the direct
part. For the reverse part use the absolutely summable primitive. The
estimates are uniform in the test, apart from its fixed size bound.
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
    {n i : ℕ}

def mismatch (i n : ℕ) (z : ℝ) :=
  raw k (cut i) f n z - P.mean * offsetMean k (cut i) z - flux P.Q z

def stepError (i n : ℕ) :=
  P.mismatch i n (n+1:ℕ) - P.mismatch i n n

def error (i n : ℕ) :=
  P.stepError i n + increment P.Q n (n+1:ℕ) - P.highRow (cut i) n

theorem slope (hn : 0 < n) (hi : n < cut i) :
    ∃ z ∈ band n, |P.stepError i n| ≤ |P.over i n z| / z^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have he : Set.Icc (n:ℝ) ↑(n+1:ℕ) ⊆ Set.Ioi 0 := fun x hx => hp.trans_le hx.1
  have hc : ContinuousOn (P.mismatch i n) (Set.Icc n (↑(n+1:ℕ):ℝ)) :=
    ((raw_cont k _ _ _).sub (continuousOn_const.mul
      (offsetMean_cont k (hn.trans hi)))).sub (flux_cont P.Q_cont) |>.mono he
  have hd (z : ℝ) (hz : z ∈ band n) (h : z ∉ edges (cut i)) :
      HasDerivAt (P.mismatch i n) (P.over i n z / z^2) z := by
    have hz' : 1 ≤ z := le_trans (by exact_mod_cast hn) hz.1.le
    have hh := ((raw_deriv k hz hi.le P.starts (P.ends i)).sub
        ((offsetMean_deriv k (hn.trans hi) hz' h).const_mul P.mean)).sub
          (flux_deriv P.Q_cont (band_pos hz) (P.Q_deriv hz))
    apply hh.congr_deriv
    unfold over;ring
  obtain ⟨z,hz,_,hw⟩ := finite_slope _ (fun z => P.over i n z / z^2) _
    (by exact_mod_cast Nat.lt_succ_self n) hc hd
  rw [abs_div,abs_of_nonneg (sq_nonneg z),Nat.cast_succ,add_sub_cancel_left,mul_one] at hw
  exact ⟨z,hz,by unfold stepError;rw [Nat.cast_succ];exact hw⟩

theorem step_limit (hn : 0 < n) :
    Tendsto (fun i => P.stepError i n) atTop (𝓝 0) := by
  have h (i : ℕ) :
      ∃ z ∈ band n, n < cut i → |P.stepError i n| ≤ |P.over i n z|/z^2 := by
    by_cases hi : n < cut i
    · obtain ⟨z,hz,he⟩ := P.slope hn hi
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨n+1/2,by rw [band,Set.mem_Ioo,Nat.cast_add_one];constructor <;> linarith,
      fun h => False.elim (hi h)⟩
  choose z hz he using h
  have ht := (P.over_limit hz).abs.div_const ((n:ℝ)^2)
  rw [abs_zero,zero_div] at ht
  refine limit_zero ht ?_
  filter_upwards [P.grow.eventually (eventually_gt_atTop n)] with i hi
  exact (he i hi).trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (hz i).1.le _))

theorem error_limit (hn : 0 < n) :
    Tendsto (fun i => P.error i n) atTop (𝓝 0) := by
  have ht := ((P.step_limit hn).add_const (increment P.Q n (n+1:ℕ))).sub (P.high_limit hn)
  rwa [zero_add,sub_self] at ht

theorem error_envelope :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ n, 0 ≤ B n) ∧
      ∀ i n, 0 < n → n < cut i → |P.error i n| ≤ B n := by
  obtain ⟨U,hU,hu,hu'⟩ := P.over_envelope
  obtain ⟨V,hV,hv,hv'⟩ := P.high_envelope
  refine ⟨fun n => U n + V n + V n,(hU.add hV).add hV,
    fun n => add_nonneg (add_nonneg (hu n) (hv n)) (hv n),fun i n hn hi => ?_⟩
  obtain ⟨z,hz,he⟩ := P.slope hn hi
  have hm := le_of_tendsto (P.high_limit hn).abs (.of_forall fun i => hv' (cut i) n hn)
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (he.trans (hu' i n z hn hi hz)) hm)) (hv' _ _ hn))

theorem identity (i : ℕ) {g : ℕ → ℝ} (hg : g 0 = 0) :
    cross k (cut i) f g = rows (cut i) (fun n => g n * P.error i n) := by
  rw [raw_sum k P.starts (P.ends i),P.high_contact (P.ends i) hg,← rows_sub]
  refine rows_congr fun n _ _ => ?_
  unfold error stepError mismatch increment
  ring

include P in
theorem vanishes (g : ℕ → ℕ → ℝ) (hg : ∀ i, g i 0 = 0)
    (hN : ∀ i, g i (cut i) = 0) {C : ℝ} (hC : ∀ i n, |g i n| ≤ C) :
    Tendsto (fun i => cross k (cut i) f (g i)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb,hb'⟩ := P.error_envelope
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have lim (n : ℕ) (hn : 0 < n) :
      Tendsto (fun i => g i n * P.error i n) atTop (𝓝 0) := by
    have ht := (P.error_limit hn).abs.const_mul C
    rw [abs_zero,mul_zero] at ht
    exact limit_zero ht (.of_forall fun i => (abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hC i n) (abs_nonneg _)))
  have hs := rows_dominated (F:=fun i n => g i n*P.error i n) (g:=fun _ => 0)
    P.grow (hB.mul_left C) (fun n => mul_nonneg hc (hb _)) lim rfl (by
      intro i n hn hi
      rcases hi.eq_or_lt with rfl|hi
      · rw [hN,zero_mul,abs_zero];exact mul_nonneg hc (hb _)
      rw [abs_mul]
      exact mul_le_mul (hC _ _) (hb' i n hn hi) (abs_nonneg _) hc)
  rw [tsum_zero] at hs
  exact hs.congr' (.of_forall fun i => (P.identity i (hg i)).symm)

end Packet

#print axioms Packet.vanishes
end ErdosWoods.Comparison.Orders.Null
