import Three.Threshold.Lower

/-!
# Numerical contradiction from the fixed comparison and the two tests

The existence of lengths satisfying these hypotheses at the required
scale is an arithmetic assumption here. None is declared as an axiom.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Three.Threshold
open Real
variable {L r d : ℝ} {p j n : ℕ}

open Simultaneous
variable {R F : Type*} [CommRing R] [Field F]
variable {E : Tests R} {τ : Size R} {φ : R →+* F}

/-- A polynomial passing the grid test must vanish at the target. -/
def UpperTest (p : ℕ) (L t : ℝ) (D : Size R) (O : Order R) (φ : R →+* F) : Prop :=
  ∀ A, Below D ((1+3*e)*L*p) A → Above O (t*L*p) A → φ A = 0

/-- The comparison (6), with the two tests of Section 5 specialized
to the three spaces used in the proof. -/
structure Comparison (p : ℕ) (L d : ℝ) (E : Tests R) (τ : Size R) (W : Order R) (φ : R →+* F) where
  main : ℝ
  combined : ℝ
  grid : ℝ
  origin : ℝ
  target : ℝ
  comparison : (d*price-gamma-2*e)*main ≤ d*price*(combined+target)+allowance
  subadditive : combined ≤ grid+origin
  at_grid : UpperTest p L (11*e) E.deg E.grid φ → grid ≤ allowance
  at_origin : UpperTest p L e E.deg E.origin φ → origin ≤ allowance
  at_target : UpperTest p L 0 E.deg W φ → target ≤ allowance
  lower : LowerTest p L E τ φ → 1 ≤ main

theorem local_upper {O : Order R} (big : 1152921504606846976 ≤ L)
    (vanish : ∀ A, O.ge 1 A → φ A = 0) :
    UpperTest p L e E.deg O φ := by
  rintro A _ ⟨n,t,u⟩
  have ep := e_pos
  have lp : 0 < L := by linarith only [big]
  have z : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) u
  have nz : 0 < n := by exact_mod_cast z
  exact vanish A (O.mono t nz)

theorem local_zero {O : Order R}
    (vanish : ∀ A, O.ge 1 A → φ A = 0) :
    UpperTest p L 0 E.deg O φ := by
  rintro A _ ⟨n,t,u⟩
  have z : 0 < (n:ℝ) := lt_of_le_of_lt (by simp) u
  have nz : 0 < n := by exact_mod_cast z
  exact vanish A (O.mono t nz)

theorem incompatible {W : Order R} (c : Comparison p L d E τ W φ)
    (low : 177299/700000 ≤ d) (up : d ≤ 3/7)
    (big : 1152921504606846976 ≤ L) (test : LowerTest p L E τ φ)
    (grid : UpperTest p L (11*e) E.deg E.grid φ)
    (origin : ∀ A, E.origin.ge 1 A → φ A = 0)
    (target : ∀ A, W.ge 1 A → φ A = 0) : False := by
  have a := c.at_grid grid
  have b := c.at_origin (local_upper big origin)
  have t := c.at_target (local_zero target)
  have small : c.combined+c.target ≤ 3*allowance := by linarith only [c.subadditive,a,b,t]
  have left := charge_pos low
  have pos : 0 < d*price-gamma-2*e := (by have := e_pos; positivity : (0:ℝ) < 101/100*e).trans left
  have fin : 101/100*e < 4*allowance := calc
    _ < d*price-gamma-2*e := left
    _ ≤ (d*price-gamma-2*e)*c.main := le_mul_of_one_le_right pos.le (c.lower test)
    _ ≤ _ := c.comparison
    _ ≤ d*price*(3*allowance)+allowance :=
      add_le_add_left (mul_le_mul_of_nonneg_left small (charge_nonneg low)) _
    _ ≤ 1*(3*allowance)+allowance := by
      have := allowance_pos
      exact add_le_add_left (mul_le_mul_of_nonneg_right (charge_small up).le (by positivity)) _
    _ = _ := by ring
  exact room.not_gt fin

#print axioms incompatible
end ErdosWoods.Three.Threshold
