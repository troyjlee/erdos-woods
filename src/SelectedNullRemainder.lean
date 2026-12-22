import SelectedNullColumn

/-!
# Uniform control of omitted logarithmic tails

After Abel summation the jumps are replaced by the bounded profile.
Even for a point one cell from the moving cutoff only a logarithm
of the cell number is lost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

variable {C x y z : ℝ} {n N M : ℕ} {f : ℕ → ℝ} (k : Mode)

theorem span_tail (h : N ≤ M) (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C)
    (A : ℕ → ℝ) (hp : ∀ i > N, 0 ≤ A i) (hd : ∀ i > N, A (i+1) ≤ A i) :
    |rows M (fun i => f i * (A i - A (i+1))) - rows N (fun i => f i * (A i - A (i+1)))|
      ≤ C * A (N+1) := by
  rw [rows_tail h]
  refine (rows_abs _ _).trans <| (rows_le (g:=fun i => C*(A (N+i)-A (N+i+1))) ?_).trans ?_
  · intro i hi _
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hd (N+i) (by omega)))]
    exact mul_le_mul_of_nonneg_right (hf _) (sub_nonneg.mpr (hd _ (by omega)))
  rw [rows_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  have ht := sum_range_sub (fun i : ℕ => -A (N+i+1)) (M-N)
  simp only [Nat.add_zero,neg_sub_neg,Nat.add_sub_of_le h] at ht
  rw [rows]
  simp only [← Nat.add_assoc] at *
  rw [ht]
  exact sub_le_self _ (hp _ (by omega))

theorem mass_tail (h : N ≤ M) (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |mass M f - mass N f| ≤ C * (1 / ↑(N+1:ℕ)) :=
  span_tail h hC hf (fun i => 1/(i:ℝ)) (fun i _ => by positivity)
    (fun i hi => one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_lt_of_lt hi)) (by exact_mod_cast Nat.le_succ i))

def loggap (k : Mode) (u : ℝ) := -(log (1-u) - k.sign * log (1+u))

theorem loggap_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    loggap k x ≤ loggap k y := by
  have hp : 0 < 1-y := sub_pos.mpr hy
  have hq : 0 < 1+x := by linarith
  cases k
  · simp only [loggap,Mode.sign,one_mul]
    exact neg_le_neg (sub_le_sub (log_le_log hp (by linarith)) (log_le_log hq (by linarith)))
  simp only [loggap,Mode.sign,neg_mul,one_mul,sub_neg_eq_add]
  rw [← log_mul (by linarith) hq.ne',← log_mul hp.ne' (by linarith)]
  exact neg_le_neg (log_le_log (by nlinarith) (by nlinarith))

theorem loggap_pos (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ loggap k x := by
  simpa [loggap] using loggap_mono k le_rfl hx hx'

theorem part_eq (hz : 0 ≤ z) (hx : z < x) : -part k x z = loggap k (z/x) := by
  rw [part,abs_of_pos (sub_pos.mpr ((div_lt_one (hz.trans_lt hx)).mpr hx))]
  rfl

theorem transform_tail (h : N ≤ M) (h0 : f 0 = 0) (hN : f N = 0) (hM : f M = 0)
    (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) (hz : 0 < z) (he : z < ↑(N+1:ℕ)) :
    |transform k M f z - transform k N f z| ≤ C * loggap k (z/↑(N+1:ℕ)) := by
  let A (i : ℕ) := -part k i z
  have ha (i : ℕ) (hi : N < i) : A i = loggap k (z/i) :=
    part_eq k hz.le (he.trans_le (by exact_mod_cast hi))
  have hp (i : ℕ) (hi : N < i) : z/i < 1 :=
    (div_lt_one (by exact_mod_cast (Nat.zero_lt_of_lt hi) : 0 < (i:ℝ))).mpr (he.trans_le (by exact_mod_cast hi))
  have hl (i : ℕ) (hi : N < i) : 0 ≤ A i := by
    rw [ha _ hi];exact loggap_pos k (by positivity) (hp _ hi)
  have hd (i : ℕ) (hi : N < i) : A (i+1) ≤ A i := by
    rw [ha _ (by omega),ha _ hi]
    exact loggap_mono k (by positivity)
      (div_le_div_of_nonneg_left hz.le (by exact_mod_cast (Nat.zero_lt_of_lt hi)) (by exact_mod_cast Nat.le_succ i)) (hp _ hi)
  have ht := span_tail h hC hf A hl hd
  rw [← jump_span h0 hM,← jump_span h0 hN,ha _ (Nat.lt_succ_self N)] at ht
  simpa only [A,transform,rows,mul_neg,sum_neg_distrib,neg_sub_neg,abs_sub_comm]
    using ht

theorem loggap_bound (hz : z ∈ band n) (hn : n < N) :
    loggap k (z/↑(N+1:ℕ)) ≤ 2*log (n+2:ℝ) := by
  have hz' := band_pos hz
  have he := hz.2
  push_cast at he
  have ht : z / ↑(N+1:ℕ) ≤ ((n:ℝ)+1)/(n+2) := by
    refine div_le_div₀ (by positivity) he.le (by positivity) ?_
    push_cast;linarith [show (n:ℝ)+1 ≤ N by exact_mod_cast hn]
  refine (loggap_mono k (by positivity) ht ((div_lt_one (by positivity)).mpr
    (by linarith))).trans ?_
  have hu : 1-((n:ℝ)+1)/(n+2) = 1/(n+2) := by field_simp;ring
  have hq : ((n:ℝ)+1)/(n+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hw := log_le_log (by positivity : 0 < 1+((n:ℝ)+1)/(n+2))
    (by linarith : 1+((n:ℝ)+1)/(n+2) ≤ (n:ℝ)+2)
  have hv := log_nonneg (show 1 ≤ 1+((n:ℝ)+1)/(n+2) from le_add_of_nonneg_right (by positivity))
  rw [loggap,hu,one_div,log_inv]
  cases k <;> rw [Mode.sign] <;> linarith

end ErdosWoods.Comparison.Orders.Null
