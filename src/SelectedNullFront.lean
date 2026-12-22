import SelectedNullWindow

/-!
# Flattening the two-sided inverse at large frequencies

The discarded slope α(T) tends to zero. Cancel it with T identical
ordinary floors of slope |α(T)|/T. Their first jump escapes every
fixed multiple of T, while their aggregate discrepancy is at most T.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def slope (T : ℕ) : ℝ := rows T (fun d => invChi oddChar d/d)/4

theorem slope_zero : Tendsto slope atTop (𝓝 0) := by
  simpa only [slope,zero_div] using! odd_slope.div_const 4

theorem window_odd (T : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |window oddChar T ⌊x⌋₊ - 2*slope T*x| ≤ 2*T := by
  let f := fun d : ℕ => (x/2)*(invChi oddChar d/d)
  have eq : 2*slope T*x = rows T f := by
    unfold slope f
    rw [rows_mul]
    ring
  rw [window,eq,← rows_sub,mul_comm (2:ℝ),← rows_const]
  refine (rows_abs _ _).trans (rows_le fun d hd _ => ?_)
  rw [show invChi oddChar d * rows (⌊x⌋₊/d) oddChar - f d =
    invChi oddChar d * (oddError ⌊x⌋₊ d - (x-⌊x⌋₊)/d/2) by unfold oddError f; ring,
    abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (invChi_bound odd_bdd d)).trans
    ((abs_sub _ _).trans ?_)
  have h := Nat.floor_le hx
  have h' := Nat.lt_floor_add_one x
  have hs : 0 ≤ x - ⌊x⌋₊ := by linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ (x-⌊x⌋₊)/d/2)]
  have he := div_le_self (show 0 ≤ x - ⌊x⌋₊ by linarith) (show (1:ℝ) ≤ d by exact_mod_cast hd)
  linarith [oddError_bdd ⌊x⌋₊ d hd]

theorem window_chi (T n : ℕ) : |window chi T n| ≤ T := by
  refine (rows_abs _ _).trans ?_
  rw [← mul_one (T:ℝ),← rows_const]
  refine rows_le fun d _ _ => ?_
  rw [chi_rows,abs_mul,abs_of_nonneg (pulse_bdd _).1]
  exact (mul_le_of_le_one_left (pulse_bdd _).1 (invChi_bound chi_abs _)).trans (pulse_bdd _).2

def faces (b c : Bool) : ℝ := if b = c then 1 else -1

theorem faces_abs (b c : Bool) : |faces b c| = 1 := by
  unfold faces;split <;> norm_num

def delay (T : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ slope T then T * (⌊|slope T|/T*x⌋₊:ℝ) else -(T * (⌊|slope T|/T*x⌋₊:ℝ))

theorem delay_close {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    |delay T x - slope T*x| ≤ T := by
  let y := |slope T|/T*x
  have h : |(T:ℝ)*⌊y⌋₊ - |slope T| * x| ≤ T := by
    rw [show |slope T| * x = T*y by unfold y;field_simp,← mul_sub,abs_mul,Nat.abs_cast]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
    · linarith [Nat.lt_floor_add_one y]
    · linarith [Nat.floor_le (show 0 ≤ y by unfold y;positivity)]
  change |(T:ℝ)*⌊|slope T|/T*x⌋₊ - |slope T| * x| ≤ T at h
  unfold delay
  split
  · next he => simpa [abs_of_nonneg he] using h
  next he =>
    rw [show slope T*x = -(|slope T| * x) by rw [abs_of_neg (lt_of_not_ge he)];ring,
      neg_sub_neg,abs_sub_comm]
    exact h

def front (T : ℕ) (b c : Bool) (x : ℝ) :=
  (window oddChar T ⌊x⌋₊ + faces b c*window chi T ⌊x⌋₊)/2 - delay T x

theorem front_bound {T : ℕ} (hT : 0 < T) (b c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    |front T b c x| ≤ 3*T := by
  have he : |faces b c * window chi T ⌊x⌋₊| ≤ T := by
    rw [abs_mul,faces_abs,one_mul];exact window_chi _ _
  unfold front
  have h := abs_le.mp (window_odd T hx)
  have hh := abs_le.mp (delay_close hT hx)
  have ht := abs_le.mp he
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) T],by linarith [Nat.cast_nonneg (α:=ℝ) T]⟩

theorem delay_starts {T A : ℕ} (hT : 0 < T) (h : |slope T| * A < 1)
    {x : ℝ} (hx : x ≤ (A:ℝ)*T) : delay T x = 0 := by
  have hb := (mul_le_mul_of_nonneg_left hx (show 0 ≤ |slope T|/T by positivity)).trans_lt
    (show |slope T|/T*(A*T) < 1 by rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)];exact h)
  have hz : ⌊|slope T|/T*x⌋₊ = 0 := Nat.floor_eq_zero.mpr hb
  simp [delay,hz]

theorem front_exact {T : ℕ} (hT : 0 < T) (h : |slope T| < 1)
    (b c : Bool) {x : ℝ} (hx : 0 ≤ x) (hxT : x ≤ T) :
    front T b c x = if b=c ∧ 1 ≤ x then 1 else 0 := by
  have hf : ⌊x⌋₊ ≤ T := by exact_mod_cast (Nat.floor_le hx).trans hxT
  rw [front,delay_starts (A:=1) hT (by simpa using h) (by simpa using hxT),
    window_full _ oddChar_mul (by simp [oddChar]) hf,window_full _ chi_mul chi_one hf,faces]
  simp only [Nat.floor_pos]
  split_ifs <;> first | tauto | ring

theorem front_small {A : ℕ} (hA : 0 < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ b c : Bool, ∀ x : ℝ, 0 ≤ x → x ≤ A*T →
      |front T b c x| ≤ ε*T := by
  have h := (slope_zero.abs.mul_const (A:ℝ)).eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| * A < 1))
  filter_upwards [window_small oddChar_mul (by simp [oddChar]) odd_bdd odd_inv_mean hA he,
    window_small chi_mul chi_one chi_abs signed_inv_mean hA he,h,
    eventually_gt_atTop 0] with T h₀ h₁ h₂ hT
  intro b c x hx hx'
  rw [front,delay_starts hT h₂ hx',sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hf : ⌊x⌋₊ ≤ A*T := by exact_mod_cast (Nat.floor_le hx).trans hx'
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,faces_abs,one_mul]
  linarith [h₀ _ hf,h₁ _ hf]
end ErdosWoods.Comparison.Orders.Null
