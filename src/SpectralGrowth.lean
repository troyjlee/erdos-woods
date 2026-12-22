import SpectralWidth

/-!
# Sublinear logarithmic cost of fixed-depth packet matrices
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Settings.Presentation
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Rows rowBound)
open Selected Discount Filtration Filtration.Clip Filter
open scoped Classical Topology

structure SublinearLog (f : ℕ → ℝ) : Prop where
  pos : ∀ m, 0 < f m
  small : Tendsto (fun m => log (f m) / (m:ℝ)) atTop (𝓝 0)

namespace SublinearLog
variable {u v : ℕ → ℝ}

theorem fixed {a : ℝ} (ha : 0 < a) : SublinearLog (fun _ => a) :=
  ⟨fun _ => ha,Trace.const_over (log a)⟩

theorem mul (hu : SublinearLog u) (hv : SublinearLog v) : SublinearLog (fun m => u m * v m) := by
  refine ⟨fun m => mul_pos (hu.pos m) (hv.pos m),?_⟩
  simp_rw [fun m => log_mul (hu.pos m).ne' (hv.pos m).ne',add_div]
  simpa only [add_zero] using hu.small.add hv.small

theorem pow (hu : SublinearLog u) (n : ℕ) : SublinearLog (fun m => (u m)^n) := by
  refine ⟨fun m => pow_pos (hu.pos m) _,?_⟩
  simp_rw [log_pow,mul_div_assoc]
  simpa only [mul_zero] using hu.small.const_mul (n:ℝ)

theorem affine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SublinearLog (fun m => a*m + b) := by
  refine ⟨fun m => by positivity,?_⟩
  have h₀ : Tendsto (fun m : ℕ => a*m + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
  have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₀
  have hx := ht.mul ((Trace.const_over b).const_add a)
  rw [zero_mul] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h : 0 < a*m+b := by positivity
  simp only [Function.comp_apply,id]
  field_simp

end SublinearLog

variable (E : Type) [Field E] [NumberField E] (s : Size) (n K : ℕ)

theorem log_copies : SublinearLog (fun m => copies E s n K m + 1) := by
  let d : ℝ := Design.count (Class E s) n K
  have hd : 0 < d := by unfold d Design.count Design.rawCount; positivity
  have h := SublinearLog.affine (show 0 < d*2 by positivity) (show 0 < d+1 by positivity)
  convert h using 1
  funext m
  simp only [copies,Rows,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one,d]
  push_cast
  ring

theorem log_row : SublinearLog (fun m => rowBound (2*m) + 1) := by
  have h := SublinearLog.affine (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 5)
  convert h using 1
  funext m
  unfold rowBound
  push_cast
  ring

theorem log_operator : SublinearLog (operatorBound E s n K) := by
  refine (log_copies E s n K).mul ((SublinearLog.fixed (by norm_num : (0:ℝ) < 2)).mul ?_)
  unfold budget Design.ceiling Design.growth
  refine SublinearLog.mul ?_ (SublinearLog.fixed (by norm_num : (0:ℝ) < 2))
  exact (SublinearLog.fixed (by positivity)).mul
    (((SublinearLog.fixed (by positivity)).mul
      (log_row.mul (SublinearLog.fixed (by positivity)))).pow _)

#print axioms log_operator
end ErdosWoods.Comparison.Orders.Radicals.Settings.Presentation
