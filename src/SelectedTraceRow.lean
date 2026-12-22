import SelectedTraceShift
import SelectedTraceLimit

/-!
# Completing the rows of the real trace kernel

Split the absolute log difference according to the order of the
endpoints. The two resulting progressions of logarithms each have
a logarithmic leading term. They cancel in the periodic difference.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

def side (m n : ℕ) :=
  -displaced m n + 2 * (if n ≤ m then log n else 0) -
    if n = m then log n else 0

def row (H m M : ℕ) := rows M (fun n => jump H n * side m n)

theorem cutoff {m M : ℕ} (hm : m ≤ M) (g : ℕ → ℝ) :
    rows M (fun n => if n ≤ m then g n else 0) = rows m g := by
  induction M,hm using Nat.le_induction with
  | base => exact rows_congr fun n _ hn => by simp only [hn,↓reduceIte]
  | succ n h ih => rw [rows_succ,ih]; simp [show ¬n+1 ≤ m by omega]

theorem select_one {m M : ℕ} (hp : 1 ≤ m) (hm : m ≤ M) (g : ℕ → ℝ) :
    rows M (fun n => if n = m then g n else 0) = g m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [rows,Nat.succ_eq_add_one,Nat.add_right_cancel_iff,sum_ite_eq',
    mem_range.mpr (show m < M from hm),↓reduceIte]

theorem row_short {m M : ℕ} (hp : 1 ≤ m) (hm : m ≤ M) (H : ℕ) :
    row H m M = - rows M (fun n => jump H n * displaced m n) +
      2 * rows m (fun n => jump H n * log n) - jump H m * log m := by
  have he (n : ℕ) : jump H n * side m n =
      (-1) * (jump H n * displaced m n) +
        2 * (if n ≤ m then jump H n * log n else 0) -
        (if n = m then jump H n * log n else 0) := by
    unfold side
    simp only [mul_ite,mul_zero]
    split_ifs <;> ring
  unfold row
  simp_rw [he]
  rw [rows_sub,rows_add,rows_mul,rows_mul,cutoff hm,select_one hp hm,neg_one_mul]

variable (H : ℕ) [NeZero H]

theorem log_jump (m : ℕ) :
    rows m (fun n => jump H n * log n) = price H m - H * ((m/H:ℕ):ℝ) * log H := by
  rw [rows_jump,fac_rows,price]
  have he : rows (m/H) (fun n => log (H*n:ℕ)) =
      rows (m/H) (fun n => log H + log n) :=
    rows_congr fun _ hn _ => log_cycles H hn
  rw [he,rows_add,fac_rows]
  simp only [rows,sum_const,card_range,nsmul_eq_mul]
  ring

theorem row_split {m : ℕ} (hp : 1 ≤ m) {N : ℕ} (h : 1 ≤ N) (hm : m ≤ H*N) :
    row H m (H*N) =
      H * renorm H m N - renorm 1 m (H*N) - 2 * m * log H +
      2 * (price H m - H * ((m/H:ℕ):ℝ) * log H) - jump H m * log m := by
  rw [row_short hp hm,rows_jump,log_jump,renorm,renorm,shifted,shifted,
    Nat.mul_div_cancel_left N (NeZero.pos H),log_cycles H h]
  simp only [one_mul,Nat.cast_one,div_one]
  field_simp [NeZero.ne (H:ℝ)]
  ring

theorem residue_one (m : ℕ) : residue 1 m = -log m := by
  have e : (m:ZMod 1) = 0 := Subsingleton.elim _ _
  simp [residue,zeroCut,e]

theorem row_split_limit (m : ℕ) :
    H * residue H m - residue 1 m - 2 * m * log H +
      2 * (price H m - H * ((m/H:ℕ):ℝ) * log H) - jump H m * log m =
    rowValue H m := by
  rw [residue_one,residue,rowValue,centered,zeroCut,jump]
  split
  next h => rw [(cast_eq_zero m).mpr h,slope_zero]; ring
  next => ring

theorem row_limit {m : ℕ} (hp : 1 ≤ m) :
    Tendsto (fun N => row H m (H*N)) atTop (𝓝 (rowValue H m)) := by
  have h := (((((renorm_limit H m).const_mul (H:ℝ)).sub
      ((renorm_limit 1 m).comp (cycles H))).sub_const (2*m*log H)).add_const
    (2 * (price H m - H * ((m/H:ℕ):ℝ) * log H))).sub_const (jump H m * log m)
  rw [row_split_limit] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1,(cycles H).eventually (eventually_ge_atTop m)]
    with N hn hm using (row_split H hp hn hm).symm

#print axioms row_limit
end ErdosWoods.Comparison.Orders.Trace
