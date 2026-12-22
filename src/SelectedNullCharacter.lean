import SelectedNullPNT
import SelectedNullPrimitive

/-!
# The character of the fourth roots of unity

The sine series at one quarter identifies both L(1,χ) and its first
derivative. Partial summation with the binary pulse gives a uniform
error bound for the unweighted series.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real Sine

def pulse (n : ℕ) : ℝ := if n%4=1 ∨ n%4=2 then 1 else 0

@[simp] theorem pulse_zero : pulse 0 = 0 := rfl

theorem pulse_bdd (n : ℕ) : 0 ≤ pulse n ∧ pulse n ≤ 1 := by
  rw [pulse];split <;> norm_num

theorem chi_sub {n : ℕ} (hn : 1 ≤ n) :
    chi n = pulse n - pulse (n-1) := by
  unfold chi pulse
  split_ifs <;> first | omega | norm_num

theorem chi_rows (n : ℕ) : rows n chi = pulse n := by
  refine (rows_congr fun k hk _ => chi_sub hk).trans ?_
  rw [rows_delta,pulse_zero,sub_zero]

theorem chi_sine (n : ℕ) : sin (angle n (1/4)) = chi n := by
  have h : angle n (1/4) = angle (n%4) (1/4) + ((n/4:ℕ):ℝ)*(2*π) := by
    unfold angle
    have h : ((n%4:ℕ):ℝ) + 4 * ((n/4:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n 4
    linear_combination -π/2 * h
  rw [h,Real.sin_add_nat_mul_two_pi,angle,chi]
  have hn := Nat.mod_lt n (by decide : 0<4)
  generalize n%4 = r at *
  interval_cases r
  · norm_num
  · norm_num [show 2*π*(1/4)*1 = π/2 by ring]
  · rw [show 2*π*(1/4)*↑(2:ℕ) = π by push_cast;ring];norm_num
  · rw [show 2*π*(1/4)*↑(3:ℕ) = π/2 + π by push_cast;ring,sin_add_pi];norm_num

theorem character_limit {f : ℕ → ℝ} {a : ℝ} (h : Control f)
    (ha : Tendsto (fun N => ∑ n ∈ range (N+1), slope f n (1/4))
      atTop (𝓝 (w (1/4) * a))) :
    Tendsto (fun N => rows N (fun n => f n / n * chi n)) atTop (𝓝 a) := by
  have hw := (w_pos (x:=1/4) (by constructor <;> norm_num)).ne'
  have hl := ((uniform h).tendsto_at (1/4)).div_const (w (1/4))
  rw [slope_eq h ha,mul_div_cancel_left₀ _ hw] at hl
  refine hl.congr' (.of_forall fun N => ?_)
  simp only [sum_range_succ',sineTerm,angle,coeff,Nat.cast_zero,div_zero,zero_mul,add_zero,
    mul_div_cancel_left₀ _ hw]
  exact rows_congr fun n _ _ => congrArg (fun x => f n / n * x) (chi_sine n)

def twistSum (N : ℕ) := rows N (fun n => chi n / (n:ℝ))

theorem partial_limit : Tendsto twistSum atTop (𝓝 (π/4)) := by
  unfold twistSum
  simpa only [Pi.one_apply,show ∀ x y : ℝ, 1/x*y = y/x by intros;ring,show π * (1/2-1/4) = π/4 by ring]
    using character_limit one_control (base_limit (1/4) (by constructor <;> norm_num))

theorem log_limit : Tendsto (fun N => rows N (fun n => log n / n * chi n))
    atTop (𝓝 (π*phi (1/4))) :=
  character_limit log_control (slope_limit (1/4))

def left (N : ℕ) := rows N (fun n => pulse n * thick n)
def right (N : ℕ) := left N + 1/(↑(N+1:ℕ):ℝ)

theorem partial_eq (N : ℕ) :
    twistSum N = left N + pulse N * (1/(↑(N+1:ℕ):ℝ)) := by
  refine (rows_congr (g:=fun n => (pulse n-pulse (n-1)) * (1/(n:ℝ)))
    fun n hn _ => by rw [chi_sub hn,mul_one_div]).trans ?_
  rw [abel,pulse_zero,zero_mul,sub_zero]
  rfl

theorem partial_interval (N : ℕ) : left N ≤ twistSum N ∧ twistSum N ≤ right N := by
  rw [partial_eq,right]
  have ht : 0 ≤ 1/(↑(N+1:ℕ):ℝ) := by positivity
  exact ⟨le_add_of_nonneg_right (mul_nonneg (pulse_bdd _).1 ht),
    add_le_add_right (mul_le_of_le_one_left ht (pulse_bdd _).2) _⟩

theorem partial_error (N : ℕ) : |twistSum N - π/4| ≤ 1/(↑(N+1:ℕ):ℝ) := by
  have ht (n : ℕ) : 0 ≤ thick (n+1) := by
    rw [thick]; exact sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (n+1)))
  have hl : Monotone left := monotone_nat_of_le_succ fun n => by
    rw [left,left,rows_succ]
    exact le_add_of_nonneg_right (mul_nonneg (pulse_bdd _).1 (ht _))
  have hr : Antitone right := antitone_nat_of_succ_le fun n => by
    rw [right,right,left,left,rows_succ]
    have h := mul_le_of_le_one_left (ht n) (pulse_bdd (n+1)).2
    unfold thick at h ⊢;linarith
  have ha : left N ≤ π/4 := ge_of_tendsto partial_limit <|
    (eventually_ge_atTop N).mono fun n hn => (hl hn).trans (partial_interval n).1
  have hb : π/4 ≤ right N := le_of_tendsto partial_limit <|
    (eventually_ge_atTop N).mono fun n hn => (partial_interval n).2.trans (hr hn)
  obtain ⟨hc,hd⟩ := partial_interval N
  unfold right at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ErdosWoods.Comparison.Orders.Null
