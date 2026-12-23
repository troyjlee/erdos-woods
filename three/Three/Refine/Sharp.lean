import Three.Rule.Apply

/-!
# Passing from an arithmetic rule to the three-term bound

The proof of Three.Rule.Apply only needs log N ≥ 2^11620 to absorb
grid and height losses. We keep the charge for R = 2^960 and the exact
factor 7 in J = 7 log N, independently of the box or level parameters.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Refine
open Simultaneous Threshold Ambient Bridge Rule
open ErdosWoods.Three.Grouped (Data level)
open w439130 w439130.w873140
open w357961.w560388
open Real
variable {N q : ℕ} {H : ℝ}

def smallCharge : ℕ := 2^11520
def smallPivot : ℕ := 2^11600

theorem smallCharge_pos : 0 < (smallCharge:ℝ) := by
  exact_mod_cast (show 0 < smallCharge by decide +kernel)

theorem smallCharge_one : 1 ≤ (smallCharge:ℝ) := by
  exact_mod_cast (show 1 ≤ smallCharge by decide +kernel)

theorem smallPivot_large : (1000000000000000:ℝ)*smallCharge ≤ smallPivot := by
  exact_mod_cast (show 1000000000000000*smallCharge ≤ smallPivot by decide +kernel)

theorem smallPivot_log : log (smallPivot:ℝ) ≤ 11600 := by
  rw [smallPivot,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem smallPaperCharge : Rule.R^12 ≤ smallCharge := by decide +kernel

private theorem relax {x y : ℝ} {D : ℕ} (hd : D ≤ smallCharge)
    (hy : 0 ≤ y) (h : smallCharge*x ≤ y) : D*x ≤ y := by
  by_cases hx : 0 ≤ x
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hx).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hx)).trans hy

def floorHeight : ℝ := (2:ℝ)^11620

private theorem room (h : floorHeight ≤ H) : 1000000*(smallPivot:ℝ) ≤ H :=
  le_trans (show 1000000*(smallPivot:ℝ) ≤ 2^11620 by exact_mod_cast (show 1000000*smallPivot ≤ 2^11620 by decide +kernel)) h

private theorem large : 100000 ≤ floorHeight := by
  unfold floorHeight
  exact_mod_cast (show 100000 ≤ 2^11620 by decide +kernel)

private theorem scaled_log (h : floorHeight ≤ H) : smallPivot * log (7*H) ≤ 8*H := by
  have pos : (0:ℝ) < smallPivot := lt_of_lt_of_le (mul_pos (by norm_num) smallCharge_pos) smallPivot_large
  have hh := room h
  have hp : 0 < H := by linarith only [pos,hh]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (7*H)/(smallPivot:ℝ))
  rw [log_div (by positivity) pos.ne'] at ht
  have bound := mul_le_mul_of_nonneg_left ht pos.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ pos.ne'] at bound
  linarith only [bound,hh,pos,mul_le_mul_of_nonneg_left smallPivot_log pos.le]

private theorem log_q (h : floorHeight ≤ H) (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*H)^10) :
    1000000000000 * (smallCharge:ℝ) * log q ≤ H := by
  have hh := room h
  have hp : 0 < (smallPivot:ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) smallCharge_pos) smallPivot_large
  have hH : 0 < H := by linarith only [hp,hh]
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have t := log_le_log (by positivity) qt
  rw [log_mul (by norm_num) (by positivity),log_pow] at t
  push_cast at t
  have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have u : log q ≤ 1+10*log (7*H) := by linarith only [t,r]
  have b := mul_le_mul_of_nonneg_left u hp.le
  have c := mul_le_mul_of_nonneg_right smallPivot_large (log_pos hq').le
  linarith only [scaled_log h,hh,b,c,hH]

private theorem loss (h : floorHeight ≤ H) (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*H)^10) :
    330 * log q ≤ H/1000000000 := by
  have hl := log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  linarith only [hl,log_q h hq qt,mul_le_mul_of_nonneg_right smallCharge_one hl.le]

private theorem grid_room (h : floorHeight ≤ H) : 100000 * (smallCharge:ℝ) ≤ H := by
  linarith only [smallCharge_pos,smallPivot_large,room h]

private theorem fits_weight (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (i : Axis) :
    den a q i * log q ≤ ((coeff i:ℝ) - 1/scale) * (7*log N) := by
  have h := loss high hq qt
  have hp := large.trans high
  have t := mul_le_mul_of_nonneg_right tiny (by linarith only [hp] : 0 ≤ log N)
  have hy := s_log hn hq
  have b := den_cost a hn hq i
  change _ ≤ (heights i - 1/scale) * _
  cases i <;> simp only [heights,scaled,den] at b ⊢ <;> push_cast at b ⊢ <;>
    linarith only [h,hp,t,hy,b]

private theorem small_budget (i : Axis) {y : ℤ} (high : floorHeight ≤ H) (small : v023688 y ≤ 100000) :
    0 ≤ ((coeff i:ℝ) - 1/scale) * (7*H) ∧ smallCharge * v023688 y ≤ 7*H := by
  have h := large.trans high
  refine ⟨mul_nonneg (by linarith only [tiny,(coeff_range i).1])
    (by linarith only [h]),?_⟩
  have le := mul_le_mul_of_nonneg_left small smallCharge_pos.le
  linarith only [le,h,grid_room high]

private theorem point_budget (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (v : Label) (i : Axis) :
    powers a q v i * log q ≤ ((coeff i:ℝ) - 1/scale) * (7*log N) ∧
    smallCharge * (v023688 (nums a q v i) - powers a q v i * log q) ≤ 7*log N := by
  cases v with
  | orig =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small_budget i high (by norm_num [v023688])
  | node j =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small_budget i high (small_cost a j i)
  | goal =>
    refine ⟨fits_weight a hn high hq qt i,?_⟩
    rw [nums,powers]
    have b := mul_le_mul_of_nonneg_left (num_cost a hn hq i) smallCharge_pos.le
    linarith only [b,log_q high hq qt,large.trans high]

private theorem factor_budget (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (avoid : ¬(q:ℤ) ∣ (Blocks.cubic N:ℤ)) :
    0 < num a q .W ∧ ¬(q:ℤ) ∣ num a q .W ∧
    2*v023688 (num a q .W) ≤ ((coeff .W:ℝ) - 1/scale) * (7*log N) := by
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  rw [num,intHeight_nat nz]
  refine ⟨by exact_mod_cast nz,fun h => avoid (h.trans (by exact_mod_cast a.dvd)),?_⟩
  change _ ≤ (heights .W - 1/scale) * _
  have c := large.trans high
  have b := mul_le_mul_of_nonneg_right tiny (by linarith only [c] : 0 ≤ log N)
  simp only [heights,scaled]
  push_cast
  linarith only [a.upper hn,b,c]

private theorem admissible {D : ℕ} (hd : D ≤ smallCharge) (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10)
    (avoid : ¬(q:ℤ) ∣ (Blocks.cubic N:ℤ)) :
    E.w077423 table D (7*log N) q (nums a q) (powers a q) := by
  constructor
  · rfl
  · intro v i
    obtain ⟨h,k⟩ := point_budget a hn high hq qt v i
    exact ⟨h,relax hd (by linarith only [large.trans high]) k⟩
  · intro v hv
    change v ≠ Label.goal at hv
    cases v
    · rfl
    · exact (hv rfl).elim
    rfl
  · intro r hr i
    obtain rfl := one_rule hr
    exact .inl rfl
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨?_,List.pairwise_singleton _ factor⟩
  intro f hf
  obtain rfl := one_factor hf
  obtain ⟨pos,away,_⟩ := factor_budget a hn high avoid
  refine ⟨pos,away,?_⟩
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  change v023688 (num a q .W) ≤ 7*log N
  rw [num,intHeight_nat nz]
  linarith only [a.upper hn,large.trans high]

variable {D J₀ : ℕ}

private theorem no_data (law : Rule.Arithmetic J₀ D) (hd : D ≤ smallCharge)
    (hn : 2 ≤ N) (high : floorHeight ≤ log N) (room : J₀ ≤ 7*log N) (a : Data N) : False := by
  have nz := Blocks.cubic_pos hn
  obtain ⟨q,hq,away,small,choose⟩ := law (7*log N) room (Blocks.cubic N) (by exact_mod_cast nz.ne')
    (avoidance_budget hn)
  obtain ⟨p,hp,L,cop,big,large,_,compare⟩ :=
    choose _ _ (admissible hd a hn high hq.one_lt small away)
  have pq : ¬p ∣ q := by
    intro h
    exact cop (dvd_mul_of_dvd_left (by exact_mod_cast h : (p:ℤ) ∣ q) _)
  have avoid : ¬p ∣ Blocks.cubic N := by
    intro h
    exact cop (dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ Blocks.cubic N) _)
  obtain ⟨t,ht⟩ := has_inverse pq
  obtain ⟨len,h,r⟩ := compare (sites a q t) (congruences a ht)
  exact impossible (a:=a) hn hq.one_lt big large avoid ht h r

theorem of_arithmetic (law : Rule.Arithmetic J₀ D) (hd : D ≤ smallCharge)
    (h : floorHeight ≤ H) (room : J₀ ≤ 7*H) : Estimate H := by
  apply estimate_of_exclusion (large.trans h)
  intro n hn high a
  exact no_data law hd hn (h.trans high) (by linarith only [room,high]) a

theorem sharp {a : ℕ} (law : Rule.Arithmetic (2^a) D) (hd : D ≤ smallCharge) (ha : 11622 ≤ a) :
    Estimate ((2:ℝ)^(a-2)) := by
  apply of_arithmetic law hd (pow_le_pow_right₀ (by norm_num) (by omega : 11620 ≤ a-2))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    (2:ℝ)^a = (2:ℝ)^2 * 2^(a-2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    _ ≤ 7 * 2^(a-2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end ErdosWoods.Three.Refine
