import OrdersDeficit
import OrdersDirections

/-!
# Finite-field saturation on the full multiplication tree

All error constants are explicit. The root has K field entries and
the relative error is bounded by 7^d times (10η + 1/√K) where d is
any prescribed bound on tree height, and 2^d divides K.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

namespace Batch
variable {η H : ℝ} {s : Shape}

def size (k : ℕ) : ℕ → ℕ
  | 0 => k
  | d+1 => 2 * size k d

theorem size_eq (k d : ℕ) : size k d = 2^d*k := by
  induction d with
  | zero => simp [size]
  | succ d ih => rw [size,ih,pow_succ]; ring

theorem childL {l r : Shape} {d : ℕ} (h : (Shape.fork l r).height ≤ d+1) :
    l.height ≤ d := (le_max_left _ _).trans (Nat.le_of_succ_le_succ h)

theorem childR {l r : Shape} {d : ℕ} (h : (Shape.fork l r).height ≤ d+1) :
    r.height ≤ d := (le_max_right _ _).trans (Nat.le_of_succ_le_succ h)

def raw (L : Series u) (F : Type) [Field F] [Finite F] (H : ℝ) (k : ℕ) :
    (d : ℕ) → {s : Shape} → {I : Sector} → Direction η s I → s.height ≤ d →
    Batch L I (size k d) F
  | _d,_,I,.leaf _ _,_ => initial L I _ F
  | 0,_,_,.fork _ _ _ _,h => False.elim ((Nat.not_succ_le_zero _) h)
  | d+1,_,_,.fork _ _ x y,h =>
    pair (raw L F H k d x (childL h)) (raw L F H k d y (childR h)) H

def allowance (d : ℕ) (η t ω q : ℝ) (n : ℕ) : ℝ :=
  7^d * t * ω * Real.log q * loss η n

theorem allowance_nonneg {q ω : ℝ} (he : 0 < η) (ht : 0 ≤ t) (hw : 0 < ω)
    (hq : 1 ≤ q) (d n : ℕ) : 0 ≤ allowance d η t ω q n := by
  have := Real.log_nonneg hq
  unfold allowance loss
  positivity

theorem to_next {d : ℕ} {q ω : ℝ} (he : 0 < η) (ht : 0 ≤ t) (hw : 0 < ω)
    (hq : 1 ≤ q) :
    allowance d η (3*t) ω q n + allowance d η (3*t) ω q n +
      t*ω*Real.log q*loss η (2*n) ≤ allowance (d+1) η t ω q (2*n) := by
  have hg := Real.log_nonneg hq
  have hm : loss η n ≤ loss η (2*n) := by
    unfold loss
    have hn : (n:ℝ) ≤ ↑(2*n) := by exact_mod_cast show n ≤ 2*n by omega
    gcongr
  have hc : 0 ≤ loss η (2*n) := by unfold loss; positivity
  have h₁ : allowance d η (3*t) ω q n ≤ allowance d η (3*t) ω q (2*n) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  apply le_trans (add_le_add (add_le_add h₁ h₁) le_rfl)
  unfold allowance
  rw [pow_succ]
  have ha := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d) (by norm_num : (1:ℝ) ≤ 7))
    (show 0 ≤ t*ω*Real.log q*loss η (2*n) by positivity)
  linarith only [ha]

theorem raw_deficit (sat : Segre.Saturated L) (pitch : Pitch η) (k d : ℕ)
    (q : Direction η s I) (h : s.height ≤ d) (ht : 0 ≤ t) (ht' : 3^d*t ≤ H) :
    (raw L F H k d q h).deficit t ≤
      Asymptotic.const u (allowance d η t I.mass (Nat.card F) (size k d)) := by
  have hq : (1:ℝ) ≤ Nat.card F := by exact_mod_cast Nat.card_pos
  induction q generalizing d t with
  | leaf I hi =>
    rw [raw,deficit_initial ht]
    exact Asymptotic.const_nonneg.mpr (allowance_nonneg pitch.pos ht I.mass_pos hq _ _)
  | @fork l r a he x y X Y =>
    cases d with
    | zero => exact False.elim ((Nat.not_succ_le_zero _) h)
    | succ d =>
      have htop : t ≤ H := le_trans
        (le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) ht'
      rw [pow_succ,mul_assoc] at ht'
      have left := X d (childL h) (by positivity : 0 ≤ 3*t) ht'
      have right := Y d (childR h) (by positivity : 0 ≤ 3*t) ht'
      rw [a.mass_left] at left
      rw [a.mass_right] at right
      rw [raw,a.mass_mid]
      apply le_trans (deficit_pair _ _ sat ht htop)
      apply le_trans (add_le_add (add_le_add left right) le_rfl)
      rw [← map_add,← map_add,he,Asymptotic.const_le]
      exact to_next pitch.pos ht a.omega_pos hq

#print axioms raw_deficit
end Batch
end ErdosWoods.Comparison.Orders.Tree
