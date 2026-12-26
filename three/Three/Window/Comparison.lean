import Three.Window.Lower
import Three.Window.Budget

/-! The arithmetic comparison after the narrower rounding fee. -/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option exponentiation.threshold 2600
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Simultaneous Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)
open Rule (Label Expr Atom Measure first others mem_nodes sites filters goal sampled allowance_eq
  scale_big count_list others_length Valid)
open Threshold (Below Above allowance)

open Rule (nums intHeight_nat congruences)
open Threshold (Estimate estimate_of_exclusion)
variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}
variable {a : Data N} {len : Measure}

open Real w439130.E w357961 w357961.w075803
open Refine (floorHeight)
open private Refine.large from Three.Refine.Sharp

def Required (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ scale * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, w077423 table Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ scale < p ∧ scale ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, w093809 q ((p : ℤ) ^ 2) (y v) (a v) (y' v)) → ∃ len,
        Volume.Tuned p depth N e scale y' len ∧ w903476 table start len (fun v l => v023688 (y v l) / J) (1001/1000 * e) (e/5)

def Law (J₀ D : ℕ) : Prop := ∀ J : ℝ, J₀ ≤ J → Required D J

def heightAt (a : Data N) (q : ℕ) (v : Label) (i : Axis) :=
  v023688 (nums a q v i) / activeHeight a

theorem weight_W (a : Data N) (q : ℕ) (hn : 2 ≤ N) :
    heightAt a q .goal .W = 99999/100000 := by
  have u := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  rw [heightAt,nums,num,intHeight_nat u]
  have t := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have l : 0 < log a.U := by linarith only [floor_U a,t]
  unfold activeHeight
  field_simp

private theorem budget (a : Data N) (hn : 2 ≤ N) :
    v023688 (Blocks.cubic N:ℤ) ≤ scale * activeHeight a := by
  rw [intHeight_nat (Blocks.cubic_pos hn)]
  have t := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  have h : (Blocks.cubic N:ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast Blocks.cubic_le hn
  have hnz := Blocks.cubic_pos hn
  have b := log_le_log (by positivity) h
  rw [log_pow] at b
  push_cast at b
  have l := (room a hn).1
  have p : 0 ≤ activeHeight a := by linarith only [l,t]
  linarith only [l,t,b,mul_le_mul_of_nonneg_right scale_big p]

theorem impossible (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) (data : Family p L a q t len)
    (rule : w903476 table start len (heightAt a q) (1001/1000*e) (e/5)) : False := by
  obtain ⟨bound,small⟩ := tested hn hq hp hl avoid ht data
  have hh := rule single (List.mem_singleton_self _)
  change ((heightAt a q .goal .W*price+0)-gamma-1001/1000*e)*len source main ≤
    (heightAt a q .goal .W*price*(len source combined+len source atGoal)+0)+e/5 at hh
  rw [weight_W a q hn,add_zero,add_zero] at hh
  have lo : (99999:ℝ)/100000 ≤ 99999/100000 := le_rfl
  have hi : (99999:ℝ)/100000 ≤ 1 := by norm_num
  have pos := charge_pos lo
  have cost : 3*allowance ≤ 1/100*e := by norm_num [allowance,e]
  have contra : 21/100*e < 1/100*e+e/5 := calc
    _ < (99999/100000)*price-gamma-1001/1000*e := pos
    _ ≤ ((99999/100000)*price-gamma-1001/1000*e)*len source main :=
      le_mul_of_one_le_right (by linarith only [pos,e_pos]) bound
    _ ≤ (99999/100000)*price*(len source combined+len source atGoal)+e/5 := hh
    _ ≤ (99999/100000)*price*(1/100*e) + e/5 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (small.trans cost) (charge_nonneg lo)) _
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_left (by have := e_pos;positivity : 0 ≤ 1/100*e) (charge_small hi).le) _
  linarith only [contra,e_pos]

variable {H : ℝ}

variable {D J₀ : ℕ}

private theorem no_data (law : Law J₀ D) (hd : D ≤ Refine.smallCharge)
    (hn : 2 ≤ N) (high : floorHeight ≤ log N) (fit : J₀ ≤ log N) (a : Data N) : False := by
  have nz := Blocks.cubic_pos hn
  have pay : J₀ ≤ activeHeight a := by linarith only [fit,(room a hn).1,Nat.cast_nonneg (α:=ℝ) J₀]
  obtain ⟨q,hq,away,small,choose⟩ := law (activeHeight a) pay (Blocks.cubic N) (by exact_mod_cast nz.ne')
    (budget a hn)
  obtain ⟨p,hp,L,cop,big,large,_,compare⟩ :=
    choose _ _ (eligible hd a hn high hq.one_lt small away)
  have pq : ¬p ∣ q := by
    intro h
    exact cop (dvd_mul_of_dvd_left (by exact_mod_cast h : (p:ℤ) ∣ q) _)
  have avoid : ¬p ∣ Blocks.cubic N := by
    intro h
    exact cop (dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ Blocks.cubic N) _)
  obtain ⟨t,ht⟩ := has_inverse pq
  obtain ⟨len,h,r⟩ := compare (sites a q t) (congruences a ht)
  exact impossible (a:=a) hn hq.one_lt big large avoid ht h r

theorem of_arithmetic (law : Law J₀ D) (hd : D ≤ Refine.smallCharge)
    (h : floorHeight ≤ H) (fit : J₀ ≤ H) : Estimate H := by
  apply estimate_of_exclusion (Refine.large.trans h)
  intro n hn high a
  exact no_data law hd hn (h.trans high) (fit.trans high) a

theorem sharp {a : ℕ} (law : Law (2^a) D) (hd : D ≤ Refine.smallCharge) (ha : 11622 ≤ a) :
    Estimate ((2:ℝ)^a) := by
  apply of_arithmetic law hd (pow_le_pow_right₀ (by norm_num) (by omega : 11620 ≤ a))
  rw [Nat.cast_pow,Nat.cast_ofNat]

def RequiredAt (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ scale * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, w077423 table Q J q y a → v023688 (y .goal .W) / J = 99999 / 100000 →
      ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ scale < p ∧ scale ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, w093809 q ((p : ℤ) ^ 2) (y v) (a v) (y' v)) → ∃ len,
        Volume.Tuned p depth N e scale y' len ∧
        w903476 table start len (fun v l => v023688 (y v l) / J) (1001/1000 * e) (111/500 * e)

def LawAt (J₀ D : ℕ) : Prop := ∀ J : ℝ, J₀ ≤ J → RequiredAt D J

theorem impossible_fine (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) (data : Family p L a q t len)
    (rule : w903476 table start len (heightAt a q) (1001/1000*e) (111/500*e)) : False := by
  obtain ⟨bound,small⟩ := tested hn hq hp hl avoid ht data
  have hh := rule single (List.mem_singleton_self _)
  change ((heightAt a q .goal .W*price+0)-gamma-1001/1000*e)*len source main ≤
    (heightAt a q .goal .W*price*(len source combined+len source atGoal)+0)+111/500*e at hh
  rw [weight_W a q hn,add_zero,add_zero] at hh
  have lo : (99999:ℝ)/100000 ≤ 99999/100000 := le_rfl
  have hi : (99999:ℝ)/100000 ≤ 1 := by norm_num
  have pos := charge_pos_fine lo
  have cost : 3*allowance ≤ 1/10000*e := by norm_num [allowance,e]
  have contra : 2221/10000*e < 1/10000*e+111/500*e := calc
    _ < (99999/100000)*price-gamma-1001/1000*e := pos
    _ ≤ ((99999/100000)*price-gamma-1001/1000*e)*len source main :=
      le_mul_of_one_le_right (by linarith only [pos,e_pos]) bound
    _ ≤ (99999/100000)*price*(len source combined+len source atGoal)+111/500*e := hh
    _ ≤ (99999/100000)*price*(1/10000*e) + 111/500*e :=
      add_le_add_left (mul_le_mul_of_nonneg_left (small.trans cost) (charge_nonneg lo)) _
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_left
      (by have := e_pos; positivity : 0 ≤ 1/10000*e) (charge_small hi).le) _
  linarith only [contra,e_pos]

private theorem no_data_at (law : LawAt J₀ D) (hd : D ≤ Refine.smallCharge)
    (hn : 2 ≤ N) (high : floorHeight ≤ log N) (fit : J₀ ≤ log N) (a : Data N) : False := by
  have nz := Blocks.cubic_pos hn
  have pay : J₀ ≤ activeHeight a := by linarith only [fit,(room a hn).1,Nat.cast_nonneg (α:=ℝ) J₀]
  obtain ⟨q,hq,away,small,choose⟩ := law (activeHeight a) pay (Blocks.cubic N)
    (by exact_mod_cast nz.ne') (budget a hn)
  obtain ⟨p,hp,L,cop,big,large,_,compare⟩ :=
    choose _ _ (eligible hd a hn high hq.one_lt small away) (weight_W a q hn)
  have pq : ¬p ∣ q := by
    intro h
    exact cop (dvd_mul_of_dvd_left (by exact_mod_cast h : (p:ℤ) ∣ q) _)
  have avoid : ¬p ∣ Blocks.cubic N := by
    intro h
    exact cop (dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ Blocks.cubic N) _)
  obtain ⟨t,ht⟩ := has_inverse pq
  obtain ⟨len,h,r⟩ := compare (sites a q t) (congruences a ht)
  exact impossible_fine (a:=a) hn hq.one_lt big large avoid ht h r

theorem sharpAt {a : ℕ} (law : LawAt (2^a) D) (hd : D ≤ Refine.smallCharge) (ha : 11622 ≤ a) :
    Estimate ((2:ℝ)^a) := by
  apply estimate_of_exclusion (Refine.large.trans
    (pow_le_pow_right₀ (by norm_num) (by omega : 11620 ≤ a)))
  intro n hn high d
  have hfl : floorHeight ≤ ((2:ℝ)^a) := pow_le_pow_right₀ (by norm_num) (by omega : 11620 ≤ a)
  have hfit : ((2^a : ℕ) : ℝ) ≤ ((2:ℝ)^a) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  exact no_data_at law hd hn (hfl.trans high) (hfit.trans high) d

#print axioms sharp
end ErdosWoods.Three.Window
