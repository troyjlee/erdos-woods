import SelectedTraceFactorial

/-!
# Folding a logarithmic row into pairs

For natural arguments truncated subtraction automatically omits the
wrong half of a logarithm. At equality both differences vanish.
Folding at the quotient leaves just one possible zero argument, whose
correction is kept explicitly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real
variable (H : ℕ) [NeZero H]

def leftLog (H m j : ℕ) := log (H*j+m%H:ℕ)
def rightLog (H m j : ℕ) := log (H*(j+1)-m%H:ℕ)

def displaced (m n : ℕ) : ℝ := log (m+n:ℕ) + log (m-n:ℕ) - log (n-m:ℕ)

def shifted (H m N : ℕ) := rows N (fun n => displaced m (H*n))

omit [NeZero H] in
theorem leftLog_center (m : ℕ) : leftLog H m (m/H) = log m := by
  rw [leftLog,Nat.div_add_mod]

omit [NeZero H] in
theorem above (m N : ℕ) :
    rows N (fun n => log (m + H*n:ℕ)) =
      (∑ j ∈ range (m/H+1+N), leftLog H m j) -
        (∑ j ∈ range (m/H+1), leftLog H m j) := by
  rw [sum_range_add,add_sub_cancel_left,rows]
  refine sum_congr rfl fun j _ => ?_
  rw [leftLog,show m/H+1+j = m/H+(j+1) by omega,mul_add H (m/H),add_right_comm (H*(m/H)),
    Nat.div_add_mod]

theorem below (m N : ℕ) :
    rows (m/H+N) (fun n => log (m-H*n:ℕ)) =
      ∑ j ∈ range (m/H), leftLog H m j := by
  rw [rows_translate]
  have hz : rows N (fun n => log (m-H*(m/H+n):ℕ)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have h : m ≤ H * (m/H+(i+1)) := (Nat.lt_mul_div_succ m (NeZero.pos H)).le.trans
      (Nat.mul_le_mul_left _ (by omega))
    dsimp only
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,log_zero]
  rw [hz,add_zero,rows,← sum_range_reflect (leftLog H m)]
  refine sum_congr rfl fun j hj => ?_
  have h : H*(j+1) ≤ H*(m/H) := Nat.mul_le_mul_left _ (mem_range.mp hj)
  rw [leftLog,Nat.sub_sub,Nat.add_comm 1 j,Nat.mul_sub]
  congr 2
  have := Nat.div_add_mod m H
  omega

omit [NeZero H] in
theorem opposite (m N : ℕ) :
    rows (m/H+N) (fun n => log (H*n-m:ℕ)) =
      ∑ j ∈ range N, rightLog H m j := by
  rw [rows_translate]
  have hz : rows (m/H) (fun n => log (H*n-m:ℕ)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have h : H * (i+1) ≤ m := (Nat.mul_le_mul_left _ (mem_range.mp hi)).trans
      (Nat.mul_div_le m H)
    dsimp only
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,log_zero]
  rw [hz,zero_add,rows]
  refine sum_congr rfl fun j _ => ?_
  rw [rightLog,mul_add]
  congr 2
  have := Nat.div_add_mod m H
  omega

theorem folded (m N : ℕ) :
    shifted H m (N + m/H) =
      (∑ j ∈ range N, (leftLog H m j - rightLog H m j)) +
      (∑ j ∈ range (2*(m/H)+1), leftLog H m (N+j)) - log m := by
  rw [shifted,add_comm N,show (fun n => displaced m (H*n)) =
      (fun n => log (m+H*n:ℕ) + log (m-H*n:ℕ) - log (H*n-m:ℕ)) from rfl,
    rows_sub,rows_add,above,below,opposite,sum_range_succ (leftLog H m) (m/H),
    leftLog_center,show m/H+1+(m/H+N) = N+(2*(m/H)+1) by omega,sum_range_add,
    sum_sub_distrib]
  ring

def zeroCut (H m : ℕ) : ℝ := if H ∣ m then log H else 0

theorem leftLog_eq (m j : ℕ) :
    leftLog H m j = log H + log (j + frac (m:ZMod H)) -
      (if j = 0 then zeroCut H m else 0) := by
  have he : ((H*j+m%H:ℕ):ℝ) = H * (j + frac (m:ZMod H)) := by
    rw [frac_nat,carry,Nat.cast_add,Nat.cast_mul,mul_add,mul_div_cancel₀ _ (NeZero.ne _)]
  rw [leftLog,he]
  rcases eq_or_ne j 0 with h|h
  · subst j
    by_cases hm : H ∣ m
    · simp [frac_nat,carry,Nat.mod_eq_zero_of_dvd hm,zeroCut,hm]
    have hpos := (frac_mem (mt (cast_eq_zero m).mp hm)).1
    simp only [Nat.cast_zero,zero_add,↓reduceIte,zeroCut,hm,sub_zero,
      log_mul (NeZero.ne (H:ℝ)) hpos.ne']
  have hi : 0 < (j:ℝ) + frac (m:ZMod H) := by
    have := Nat.pos_of_ne_zero h
    unfold frac
    positivity
  simp only [h,↓reduceIte,sub_zero,log_mul (NeZero.ne (H:ℝ)) hi.ne']

theorem rightLog_eq (m j : ℕ) :
    rightLog H m j = log H + log (j + 1 - frac (m:ZMod H)) := by
  have hh := NeZero.pos H
  have hp : m%H < H*(j+1) :=
    lt_of_lt_of_le (Nat.mod_lt _ hh) (Nat.le_mul_of_pos_right _ (by omega))
  have he : ((H*(j+1) - m%H:ℕ):ℝ) = H * (j + 1 - frac (m:ZMod H)) := by
    rw [Nat.cast_sub hp.le,frac_nat,carry,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_sub,
      mul_div_cancel₀ _ (NeZero.ne _)]
  have hne : (j:ℝ)+1-frac (m:ZMod H) ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact (by exact_mod_cast (Nat.sub_pos_of_lt hp).ne' : ((H*(j+1)-m%H:ℕ):ℝ) ≠ 0) he
  rw [rightLog,he,log_mul (NeZero.ne _) hne]

end ErdosWoods.Comparison.Orders.Trace
