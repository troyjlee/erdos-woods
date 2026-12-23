import Three.Rule.Admissible

/-!
# Applying the arithmetic comparison at a variable height

Every hypothesis except the arithmetic prime and length theorem is
discharged for this rule. This formulation allows separate uses of
the existing uniform theorem and any improvement of its constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


variable {D J₀ : ℕ}

theorem avoidance_budget (hn : 2 ≤ N) :
    v023688 (Grouped.cubic N:ℤ) ≤ scale * (7*log N) := by
  rw [intHeight_nat (Grouped.cubic_pos hn)]
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h : (Grouped.cubic N:ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast Blocks.cubic_le hn
  have hnz := Grouped.cubic_pos hn
  have b := log_le_log (by positivity) h
  rw [log_pow] at b
  push_cast at b
  have p := log_pos hn'
  linarith only [b,p,mul_le_mul_of_nonneg_right scale_big p.le]

abbrev Arithmetic (J₀ D : ℕ) := w123803 table start e J₀ D

theorem no_data (law : Arithmetic J₀ D) (hd : D ≤ charge)
    (hn : 2 ≤ N) (high : cutoff ≤ log N) (room : J₀ ≤ 7*log N) (a : Data N) : False := by
  have nz := Grouped.cubic_pos hn
  obtain ⟨q,hq,away,small,choose⟩ := law (7*log N) room (Grouped.cubic N) (by exact_mod_cast nz.ne')
    (avoidance_budget hn)
  obtain ⟨p,hp,L,cop,big,large,_,compare⟩ :=
    choose _ _ (admissible hd a hn high hq.one_lt small away)
  have pq : ¬p ∣ q := by
    intro h
    exact cop (dvd_mul_of_dvd_left (by exact_mod_cast h : (p:ℤ) ∣ q) _)
  have avoid : ¬p ∣ Grouped.cubic N := by
    intro h
    exact cop (dvd_mul_of_dvd_right (by exact_mod_cast h : (p:ℤ) ∣ Grouped.cubic N) _)
  obtain ⟨t,ht⟩ := has_inverse pq
  obtain ⟨len,h,r⟩ := compare (sites a q t) (congruences a ht)
  exact impossible (a:=a) hn hq.one_lt big large avoid ht h r

theorem of_arithmetic (law : Arithmetic J₀ D) (hd : D ≤ charge)
    (h : cutoff ≤ H) (room : J₀ ≤ 7*H) : Estimate H := by
  apply estimate_of_exclusion (cutoff_large.trans h)
  intro n hn high a
  exact no_data law hd hn (h.trans high) (by linarith only [room,high]) a

/-- The requested constant, conditional on the sharper prime and length estimate. -/
theorem sharp (law : Arithmetic (2^31403743) (R^12)) : Estimate cutoff := by
  apply of_arithmetic law paper_charge le_rfl
  rw [Nat.cast_pow,Nat.cast_ofNat]
  change cutoff ≤ 7*cutoff
  linarith only [cutoff_large]

#print axioms of_arithmetic
#print axioms sharp
end ErdosWoods.Three.Rule
