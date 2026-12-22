import SelectedNullMean

/-!
# The mean fractional part of N/n

Count under the hyperbola by transposing its two short arms. This
provides the Euler constant in the principal reverse-dilation term.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

def residue (N n : ℕ) := (N:ℝ)/n - ↑(N/n : ℕ)

theorem residue_bound (N n : ℕ) (hn : 0 < n) :
    0 ≤ residue N n ∧ residue N n ≤ 1 := by
  refine ⟨sub_nonneg.mpr Nat.cast_div_le,sub_le_iff_le_add'.mpr ?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ N hn).le

theorem quotient_mesh (K N n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    |(N:ℝ)/n - ↑(K*N/n:ℕ)/(K:ℝ)| ≤ 1/K := by
  have h := residue_bound (K*N) n hn
  rw [show (N:ℝ)/n - ↑(K*N/n:ℕ)/(K:ℝ) = residue (K*N) n / K by
    unfold residue;rw [Nat.cast_mul];field_simp,abs_of_nonneg (div_nonneg h.1 (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem mesh_div (K N n : ℕ) (hK : 0 < K) :
    K*N/n/K = N/n := by
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm n,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ hK]

namespace Division

def rect (N m n : ℕ) := rows m fun i =>
  rows n fun j => if i*j ≤ N then (1:ℝ) else 0

theorem rect_arm {m N : ℕ} :
    rect N m N = rows m fun i => ↑(N/i:ℕ) := by
  refine rows_congr fun i hi _ => ?_
  have h : ∀ j, i*j ≤ N ↔ j ≤ N/i := fun j => by
    rw [Nat.le_div_iff_mul_le hi,mul_comm]
  simp only [h,rows_cut,rows_const,min_eq_right (Nat.div_le_self _ _),mul_one]

theorem hyperbola (N : ℕ) :
    rows N (fun i => (↑(N/i:ℕ):ℝ)) =
      2*rows N.sqrt (fun i => ↑(N/i:ℕ)) - (N.sqrt:ℝ)^2 := by
  let k := N.sqrt
  let f : ℕ → ℕ → ℝ := fun i j => if i*j ≤ N then 1 else 0
  let g (i : ℕ) := if i ≤ k then (1:ℝ) else 0
  have hg : rows N g = k := by
    simp only [g,rows_cut,rows_const,min_eq_right (Nat.sqrt_le_self N),mul_one,k]
  have hp (i j : ℕ) : f i j =
      (if i ≤ k then f i j else 0) +
      (if j ≤ k then f j i else 0) - g i * g j := by
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
    · have he : i*j ≤ N := (Nat.mul_le_mul hi hj).trans (Nat.sqrt_le _)
      have he' : j*i ≤ N := by rwa [Nat.mul_comm]
      simp [f,g,hi,hj,he,he']
    · simp [g,hi,hj]
    · simp [f,g,hi,hj,Nat.mul_comm i j]
    · have he : N < i*j := (Nat.lt_succ_sqrt N).trans_le
        (Nat.mul_le_mul (Nat.lt_of_not_ge hi) (Nat.lt_of_not_ge hj))
      simp [f,g,hi,hj,not_le.mpr he]
  have ht (i : ℕ) :
      rows N (f i) =
       rows N (fun j => if i ≤ k then f i j else 0) +
       rows N (fun j => if j ≤ k then f j i else 0) -
       g i * k := by
    rw [← hg,← rows_mul,← rows_add,← rows_sub]
    exact rows_congr fun j _ _ => hp i j
  have hx (i : ℕ) : rows N (fun j => if i ≤ k then f i j else 0) =
      if i ≤ k then rows N (f i) else 0 := by
    by_cases hh : i ≤ k <;> simp only [hh,ite_true,ite_false,rows_const,mul_zero]
  rw [← rect_arm,← rect_arm]
  change rows N (fun i => rows N (f i)) = 2*rows k (fun i => rows N (f i)) - (k:ℝ)^2
  rw [rows_congr (N:=N) (f:=fun i => rows N (f i))
    (g:=fun i => rows N (fun j => if i ≤ k then f i j else 0) +
       rows N (fun j => if j ≤ k then f j i else 0) -
       g i * k) (fun i _ _ => ht i),rows_sub,rows_add]
  rw [rows_swap N N (fun i j => if j ≤ k then f j i else 0)]
  simp only [hx,rows_cut,min_eq_right (show k ≤ N from Nat.sqrt_le_self N)]
  simp_rw [mul_comm (g _),rows_mul,hg]
  ring

theorem remainder_eq (N m : ℕ) :
    rows m (fun i => (↑(N/i:ℕ):ℝ)) =
      N*harm m - rows m (residue N) := by
  rw [harm,← rows_mul,← rows_sub]
  refine rows_congr fun n _ _ => ?_
  unfold residue
  ring

theorem grow : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a*a)] with n hn
  exact le_of_not_gt fun h => (Nat.not_lt.mpr hn) (Nat.sqrt_lt.mp h)

theorem short_over :
    Tendsto (fun N : ℕ => (N.sqrt:ℝ)/N) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun N => by positivity) ?_
    ((const_over 1).comp grow)
  filter_upwards [grow.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with N hN h
  change (N.sqrt:ℝ)/N ≤ 1/(N.sqrt:ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.sqrt_le N

theorem square_over :
    Tendsto (fun N : ℕ => (N.sqrt:ℝ)^2/N) atTop (𝓝 1) := by
  have h := ((short_over.const_mul 2).add (const_over 1)).const_sub 1
  rw [mul_zero,zero_add,sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have hm : (N:ℝ) < ((N.sqrt:ℝ)+1)*(↑N.sqrt+1) := by
      exact_mod_cast Nat.lt_succ_sqrt N
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul,sq]
    exact_mod_cast Nat.sqrt_le N

theorem short_error : Tendsto (fun N => rows N.sqrt (residue N)/(N:ℝ)) atTop (𝓝 0) := by
  refine limit_zero short_over (.of_forall fun N => ?_)
  rw [abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (rows_abs _ _).trans ((rows_le (g:=fun _ => 1) ?_).trans ?_)
  · intro n hn _
    rw [abs_of_nonneg (residue_bound N n hn).1]
    exact (residue_bound N n hn).2
  rw [rows_const,mul_one]

theorem residue_limit : Tendsto (fun N => rows N (residue N)/(N:ℝ))
    atTop (𝓝 (1-eulerMascheroniConstant)) := by
  have hl := square_over.log one_ne_zero
  rw [log_one] at hl
  have H := ((((harm_limit.sub ((harm_limit.comp grow).const_mul 2)).sub hl).add
    (short_error.const_mul 2)).add square_over)
  rw [show eulerMascheroniConstant - 2*eulerMascheroniConstant - 0 + 2*0 + 1 =
    1-eulerMascheroniConstant by ring] at H
  refine H.congr' ?_
  filter_upwards [grow.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with N hN h
  have e := hyperbola N
  rw [remainder_eq,remainder_eq] at e
  dsimp only [Function.comp_apply]
  rw [log_div (by positivity) (by positivity),log_pow]
  push_cast
  field_simp
  linarith

end Division
end ErdosWoods.Comparison.Orders.Null
