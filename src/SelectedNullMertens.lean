import SelectedNullDivision
import SelectedNullPNT

/-!
# Principal Mertens constant

Transfer ordinary PNT to the bounded fractional-part term in the
factorial identity. The hyperbola count and Stirling isolate −γ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Stirling
open scoped ArithmeticFunction.vonMangoldt

theorem stirling_leading : Tendsto (fun N : ℕ => fac N/N - log N)
    atTop (𝓝 (-1)) := by
  have ht := (tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos_of_pos pi_pos).ne').div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H := (ht.add (((const_over (log 2)).add log_over).const_mul (1/2))).sub_const 1
  rw [zero_add,zero_add,mul_zero,zero_sub] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [log_stirlingSeq_formula,log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_exp,fac]
  field_simp
  ring

theorem disc_floor : Tendsto (fun N : ℕ => rows N (fun n => Λ n * residue N n) / N)
    atTop (𝓝 (1-eulerMascheroniConstant)) := by
  obtain ⟨D,hD,h,_⟩ := pnt_abs
  have ht := pnt_zero.transfer hD.le h residue (C:=1) zero_le_one
    (fun N n hn _ => (abs_of_nonneg (residue_bound N n hn).1).le.trans
      (residue_bound N n hn).2) (by
      intro K hK
      refine ⟨fun j => (j:ℝ)/K - ↑(j/K:ℕ),fun N n hn _ => ?_⟩
      dsimp only;rw [residue,mesh_div K N n hK,sub_sub_sub_cancel_right]
      exact quotient_mesh K N n hK hn)
  have hw := ht.add Division.residue_limit
  rw [zero_add] at hw
  refine hw.congr' (.of_forall fun N => ?_)
  dsimp only
  rw [← add_div,← rows_add]
  congr 1
  exact rows_congr fun n _ _ => by ring

theorem disc_exact (N : ℕ) :
    rows N (fun n => Λ n / (n:ℝ)) =
      fac N/N + rows N (fun n => Λ n * residue N n) / N := by
  rcases eq_or_ne N 0 with rfl|hN
  · simp
  rw [← add_div,← mangoldt_floor (le_refl N),sum_range_succ']
  have hm : (Λ 0 : ℝ) = 0 := by simp
  rw [hm,zero_mul,add_zero,eq_div_iff (by positivity : (N:ℝ) ≠ 0),mul_comm,← rows_mul]
  change rows N _ = rows N (fun n => Λ n * ↑(N/n:ℕ)) + _
  rw [← rows_add]
  refine rows_congr fun n _ _ => ?_
  unfold residue
  ring

theorem principal : Tendsto (fun N : ℕ =>
    rows N (fun n => Λ n / (n:ℝ)) - log N) atTop (𝓝 (-eulerMascheroniConstant)) := by
  have ht := stirling_leading.add disc_floor
  rw [show -1 + (1-eulerMascheroniConstant) = -eulerMascheroniConstant by ring] at ht
  refine ht.congr' (.of_forall fun N => ?_)
  dsimp only
  rw [disc_exact]
  ring

end ErdosWoods.Comparison.Orders.Null
