import SelectedNullClip

/-!
# Exact summation of the higher-frequency interaction

For the m-fold dilation, each unit cell splits into m subintervals.
The primitive on each subinterval is affine, allowing the reverse
term to be summed without a limiting argument or endpoint conventions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open scoped ArithmeticFunction.vonMangoldt

variable {k : Mode} {f g : ℕ → ℝ} {cut : ℕ → ℕ} {N m j n : ℕ}

theorem regroup (u : ℕ → ℝ) (hg : g 0 = 0) (hm : 0 < m) (N : ℕ) :
    (∑ j ∈ range ((N+1)*m), u j * g (j/m)) =
      rows N (fun n => g n * ∑ j ∈ range m, u (n*m+j)) := by
  induction N with
  | zero =>
    rw [zero_add,one_mul,rows_zero]
    exact sum_eq_zero fun j hj => by rw [Nat.div_eq_of_lt (mem_range.mp hj),hg,mul_zero]
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,rows_succ,mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_comm _ j,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt (mem_range.mp hj),
      zero_add,Nat.add_comm j,mul_comm]

theorem regroup_cut (u : ℕ → ℝ) (hu : u N = 0) (hg : g 0 = 0) (hm : 0 < m) :
    rows N (fun j => u j * g (j/m)) =
      rows N (fun n => g n * ∑ j ∈ range m, if n*m+j < N then u (n*m+j) else 0) := by
  rw [← regroup (fun j => if j < N then u j else 0) hg hm N]
  simp only [ite_mul,zero_mul,← sum_filter]
  have he : {j ∈ range ((N+1)*m) | j < N} = range N := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le ((Nat.le_succ N).trans
      (Nat.le_mul_of_pos_right _ hm))
  have ht := rows_shift N (fun j => u j * g (j/m))
  rw [Nat.zero_div,hg,mul_zero,hu,zero_mul,add_zero,add_zero] at ht
  rw [he,ht]

namespace Packet

variable (P : Packet k f cut)

def high (m : ℕ) (z : ℝ) :=
  discount m * flux (P.P m) z - P.mean * (Λ m*k.char m/m) / z

theorem high_jump (hm : 0 < m) (hj : 0 < j) :
    P.high m (↑(j+1:ℕ)/m) - P.high m (j/m) =
      Λ m * k.char m * f j * thick j := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : ∀ z ∈ Set.Ioo (↑j/(m:ℝ)) (↑(j+1:ℕ)/(m:ℝ)),
      HasDerivAt (P.P m) (m*k.char m*(f j-P.mean)) z := by
    intro z hz
    refine P.P_deriv hm ⟨?_,?_⟩
    · rw [mul_comm];exact (div_lt_iff₀ hm').mp hz.1
    rw [mul_comm];exact (lt_div_iff₀ hm').mp hz.2
  have ht := increment_affine (P.P_cont m) (by positivity : 0 < ↑j/(m:ℝ))
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm'.le) hd
  rw [increment] at ht
  rw [high,high,sub_sub_sub_comm,← mul_sub,ht,discount,thick]
  field_simp
  ring

theorem high_clipped (hm : 0 < m) (hj : 0 < j) (N : ℕ) :
    P.high m (clip N m (↑(j+1:ℕ)/m)) - P.high m (clip N m (j/m)) =
      if j < N then Λ m * k.char m * f j * thick j else 0 := by
  rw [clip,clip]
  split
  · next h =>
    rw [min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)),
      min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _))]
    exact P.high_jump hm hj
  next h =>
    rw [min_eq_right (div_le_div_of_nonneg_right
      (by exact_mod_cast (show N ≤ j+1 by omega)) (Nat.cast_nonneg _)),
      min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h)
        (Nat.cast_nonneg _)),sub_self]

theorem high_block (hm : 0 < m) (hn : 0 < n) (N : ℕ) :
    (∑ j ∈ range m, if n*m+j < N then Λ m*k.char m*f (n*m+j)*thick (n*m+j) else 0) =
      P.high m (clip N m (n+1:ℕ)) - P.high m (clip N m n) := by
  have hh (j : ℕ) : 0 < n*m+j := by positivity
  have ht := sum_range_sub
    (fun j => P.high m (clip N m (↑(n*m+j:ℕ)/(m:ℝ)))) m
  have h : ((↑(n*m+m:ℕ):ℝ)/(m:ℝ)) = ↑(n+1:ℕ) := by push_cast;field_simp
  have h' : ((↑(n*m:ℕ):ℝ)/(m:ℝ)) = n := by push_cast;field_simp
  simp only [Nat.add_zero,h,h'] at ht
  refine Eq.trans ?_ ht
  exact sum_congr rfl fun j _ => by rw [← Nat.add_assoc,high_clipped P hm (hh j)]

theorem high_regroup (hm : 0 < m) (hN : f N = 0) (hg : g 0 = 0) :
    Λ m * k.char m * pair N f g m =
      rows N (fun n => g n * (P.high m (clip N m (n+1:ℕ)) - P.high m (clip N m n))) := by
  have hh := regroup_cut (fun j => Λ m*k.char m*f j*thick j)
    (by rw [hN,mul_zero,zero_mul]) hg hm
  rw [pair,← rows_mul]
  refine Eq.trans ?_ (hh.trans ?_)
  · exact rows_congr fun j _ _ => by ring
  exact rows_congr fun n hn _ => congrArg (g n * ·) (P.high_block hm hn N)

def highRow (N n : ℕ) :=
  rows N fun m => discount m * increment (P.P m) (clip N m n) (clip N m (n+1:ℕ))

theorem high_contact (hN : f N = 0) (hg : g 0 = 0) :
    contact k N f g =
      rows N (fun n => g n * (P.highRow N n +
        P.mean*(offsetMean k N (n+1:ℕ) - offsetMean k N n))) := by
  unfold contact
  refine (rows_congr (fun m hm _ => P.high_regroup hm hN hg)).trans ?_
  rw [rows_swap]
  refine rows_congr fun n _ _ => ?_
  rw [highRow,offsetMean,offsetMean,← rows_sub,← rows_mul,← rows_add,← rows_mul]
  exact rows_congr fun m _ _ => by unfold high increment;ring

end Packet
end ErdosWoods.Comparison.Orders.Null
