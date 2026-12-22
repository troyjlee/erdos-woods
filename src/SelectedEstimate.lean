import SelectedSample

/-!
# Weighted estimates on clean panels

The reciprocal width is the exact weight of a sample. An oscillation
bound therefore controls the global quadrature error by the total
width, without a factor for the number of subintervals.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset Real
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical


variable {B I : Band} {C : Finset ℝ} {f : ℝ → ℝ} {m δ : ℝ}

theorem Total.linear (I : Band) : Total I.lo I.hi (fun u => u) I.len := by
  refine ⟨.of_continuous I.pos I.lt.le continuous_id,?_⟩
  simpa only [zero_add,one_mul,zero_mul,Band.len] using
    weightIntegral_affine I.pos I.lt.le 0 1

theorem Total.restrict (h : Total B.lo B.hi f m) (hi : I ≤ B) :
    Total I.lo I.hi f (weightIntegral f I.lo I.hi) := by
  obtain ⟨ha,hb⟩ := Band.le_iff.mp hi
  exact ⟨h.integrable.restrict ha I.lt.le hb,rfl⟩

theorem Total.estimate (h : Total I.lo I.hi f m)
    (osc : ∀ z ∈ I, |f (sample I) - f z| ≤ δ) :
    |I.width * f (sample I) - m| ≤ I.width * δ := by
  have lo := Total.constant I (f (sample I) - δ)
  have hi := Total.constant I (f (sample I) + δ)
  have hlo : (f (sample I)-δ) * I.width ≤ m := by
    rw [← lo.value,← h.value]
    apply weightIntegral_mono_open I.lt.le lo.integrable h.integrable
    intro z hz
    exact sub_le_comm.mp (abs_le.mp (osc z ⟨hz.1.le,hz.2⟩)).2
  have hhi : m ≤ (f (sample I)+δ) * I.width := by
    rw [← hi.value,← h.value]
    apply weightIntegral_mono_open I.lt.le h.integrable hi.integrable
    intro z hz
    linarith only [(abs_le.mp (osc z ⟨hz.1.le,hz.2⟩)).1]
  rw [abs_le]
  constructor <;> linarith

namespace Division

variable (R : Division B C)

theorem estimate_exact (hf : Total B.lo B.hi f m)
    (flat : ∀ I ∈ R.parts, ∀ u ∈ I, ∀ v ∈ I, f u = f v) : R.estimate f = m := by
  have hh := R.flat (f:=f) (fun I => f (sample I))
    (fun I hI u hu => flat I hI u hu _ (sample_mem I))
  exact (sum_congr rfl (fun _ _ => mul_comm ..)).trans (hh.value.symm.trans hf.value)

theorem estimate_error (hf : Total B.lo B.hi f m)
    (osc : ∀ I ∈ R.parts, ∀ u ∈ I, |f (sample I) - f u| ≤ δ) :
    |R.estimate f - m| ≤ B.width * δ := by
  have h := R.total (f:=f) (fun I => weightIntegral f I.lo I.hi)
    (fun I hI => hf.restrict (R.under I hI))
  rw [estimate,← (h.value.symm.trans hf.value),← R.widths,sum_mul,← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun I hI =>
    (hf.restrict (R.under I hI)).estimate (osc I hI))

theorem lengths : ∑ I ∈ R.parts, I.len = B.len :=
  (R.total (f:=fun u => u) Band.len fun I _ => Total.linear I).value.symm.trans
    (Total.linear B).value

end Division

variable (s : Size) (p : Nat.Primes) (extra : Finset ℝ)

theorem base_width_le_one (p : Nat.Primes) : (base p).width ≤ 1 := by
  rw [Band.width,show (base p).lo = 1 from rfl,div_one]
  exact sub_le_self _ (one_div_pos.mpr (base p).hi_pos).le

theorem sampled_flag (hδ : 0 < δ) :
    |(sampled s p extra δ).estimate (fun u => u) - log p.val| ≤ δ := by
  have h := (sampled s p extra δ).estimate_error (Total.linear (base p))
    (fun I hI u hu => sampled_fine s p extra hδ I hI _ (sample_mem I) u hu)
  have he : (base p).len = log p.val := by simp [Band.len,base]
  rw [he] at h
  exact h.trans (mul_le_of_le_one_left hδ.le (base_width_le_one p))

end ErdosWoods.Comparison.Orders.Haar
