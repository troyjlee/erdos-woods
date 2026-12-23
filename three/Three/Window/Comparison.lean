import Three.Window.Lower
import Three.Refine.Sharp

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
open Rule (Label Expr Atom Measure coeff first others mem_nodes sites filters goal sampled allowance_eq
  scale_big coeff_ok coeff_le count_list others_length Valid)
open Threshold (Below Above allowance)

open Rule (ratHeight height_W avoidance_budget congruences)
open Threshold (density_range density Estimate estimate_of_exclusion)
variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}
variable {a : Data N} {len : Measure}

open Real w439130.E w357961 w357961.w075803
open Refine (floorHeight)
open private Refine.large Refine.admissible from Three.Refine.Sharp

def Required (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ scale * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, w077423 Rule.table Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ scale < p ∧ scale ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, w093809 q ((p : ℤ) ^ 2) (y v) (a v) (y' v)) → ∃ len,
        Volume.Tuned p depth N e scale y' len ∧ w903476 table start len (fun v l => v023688 (y v l) / J) (1001/1000 * e) (e/12)

def Law (J₀ D : ℕ) : Prop := ∀ J : ℝ, J₀ ≤ J → Required D J

theorem impossible (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) (data : Family p L a q t len)
    (rule : w903476 table start len (ratHeight a q) (1001/1000*e) (e/12)) : False := by
  obtain ⟨bound,small⟩ := tested hn hq hp hl avoid ht data
  have hh := rule single (List.mem_singleton_self _)
  change ((ratHeight a q .goal .W*price+0)-gamma-1001/1000*e)*len source main ≤
    (ratHeight a q .goal .W*price*(len source combined+len source atGoal)+0)+e/12 at hh
  rw [height_W a q hn,add_zero,add_zero] at hh
  obtain ⟨lo,hi⟩ := density_range a hn
  have pos := charge_pos lo
  have cost : 3*allowance ≤ 1/100*e := by norm_num [allowance,e]
  have contra : 1/10*e < 1/100*e+e/12 := calc
    _ < density a*price-gamma-1001/1000*e := pos
    _ ≤ (density a*price-gamma-1001/1000*e)*len source main :=
      le_mul_of_one_le_right (by linarith only [pos,e_pos]) bound
    _ ≤ density a*price*(len source combined+len source atGoal)+e/12 := hh
    _ ≤ density a*price*(1/100*e) + e/12 :=
      add_le_add_left (mul_le_mul_of_nonneg_left (small.trans cost) (charge_nonneg lo)) _
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_left (by have := e_pos;positivity : 0 ≤ 1/100*e) (charge_small hi).le) _
  linarith only [contra,e_pos]

variable {H : ℝ}

variable {D J₀ : ℕ}

private theorem no_data (law : Law J₀ D) (hd : D ≤ Refine.smallCharge)
    (hn : 2 ≤ N) (high : floorHeight ≤ log N) (room : J₀ ≤ 7*log N) (a : Data N) : False := by
  have nz := Blocks.cubic_pos hn
  obtain ⟨q,hq,away,small,choose⟩ := law (7*log N) room (Blocks.cubic N) (by exact_mod_cast nz.ne')
    (avoidance_budget hn)
  obtain ⟨p,hp,L,cop,big,large,_,compare⟩ :=
    choose _ _ (Refine.admissible hd a hn high hq.one_lt small away)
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
    (h : floorHeight ≤ H) (room : J₀ ≤ 7*H) : Estimate H := by
  apply estimate_of_exclusion (Refine.large.trans h)
  intro n hn high a
  exact no_data law hd hn (h.trans high) (by linarith only [room,high]) a

theorem sharp {a : ℕ} (law : Law (2^a) D) (hd : D ≤ Refine.smallCharge) (ha : 11622 ≤ a) :
    Estimate ((2:ℝ)^(a-2)) := by
  apply of_arithmetic law hd (pow_le_pow_right₀ (by norm_num) (by omega : 11620 ≤ a-2))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    (2:ℝ)^a = (2:ℝ)^2 * 2^(a-2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    _ ≤ 7 * 2^(a-2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms sharp
end ErdosWoods.Three.Window
