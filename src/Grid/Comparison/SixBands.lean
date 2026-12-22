module

public import Grid.Comparison.SixOrdinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two columns of evaluation bands

The measure is dz/z². The initial band in column 1 has one extra layer
over a symmetric interval of width twice the parameter w. The finite
denominator cost and total mass are rational. We enclose the main gain
by evaluating its logarithmic primitive at the band ends.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real

structure Slot where
  k : ℕ
  i : ℕ
  deriving DecidableEq, Repr

def Size.slots (s : Size) : List Slot :=
  ((List.range (s.number+1)).map (Slot.mk 1)) ++
    ((List.range (s.number/2+1)).map (Slot.mk 5))

namespace Slot

def a (x : Slot) : ℕ := 12*x.i+x.k
def b (x : Slot) : ℕ := 12*x.i+12-x.k
def order (x : Slot) : ℕ := 2*x.i+1

def mass (s : Size) (x : Slot) : ℚ :=
  vol x.a x.b + if x.k = 1 ∧ x.i = 0 then mass2 s else 0

theorem ranges {s : Size} {x : Slot} (hx : x ∈ s.slots) :
    (x.k = 1 ∧ x.i ≤ s.number) ∨ (x.k = 5 ∧ x.i ≤ s.number/2) := by
  rcases x with ⟨k,i⟩
  simp [Size.slots] at hx
  simp only
  omega

theorem edges {s : Size} {x : Slot} (hx : x ∈ s.slots) :
    0 < x.a ∧ x.a < 6*x.order ∧ 6*x.order < x.b := by
  have := ranges hx
  unfold a b order
  omega

theorem mass_pos {s : Size} {x : Slot} (hx : x ∈ s.slots) : 0 < mass s x := by
  obtain ⟨ha, hl, hr⟩ := edges hx
  have hab := hl.trans hr
  have hv : 0 < vol x.a x.b := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt (by exact_mod_cast ha) (by exact_mod_cast hab)
  exact add_pos_of_pos_of_nonneg hv
    (by split <;> first | exact (Spectral.mass_pos s).le | exact le_rfl)

end Slot

def totalMass (s : Size) : ℚ := (s.slots.map (Slot.mass s)).sum

def denominator (s : Size) : ℚ :=
  (s.slots.map fun x => x.mass s * (x.i+x.k/12 : ℚ)).sum

theorem map_bound {α : Type} {f g : α → ℝ} (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h _ (by simp)) (ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')))

theorem rat_sum {α : Type} (xs : List α) (f : α → ℚ) :
    ((xs.map f).sum:ℝ) = (xs.map fun x => (f x : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]

def centerRatio (i : ℕ) (a b : ℚ) : ℚ := (6*(2*i+1) : ℚ)^2 / (a*b)

def chargePart (i : ℕ) (b : ℚ) : ℚ := (2*i+1)*vol (6*(2*i+1)) b

noncomputable def charge (i : ℕ) (a b : ℚ) : ℝ :=
  (chargePart i b : ℝ) + log (centerRatio i a b)/12

def chargeVia (L : ℚ → ℚ) (i : ℕ) (a b : ℚ) : ℚ :=
  chargePart i b + L (centerRatio i a b)/12

theorem charge_bounds (i : ℕ) (a b : ℚ) :
    (chargeVia Directed.lo i a b : ℝ) ≤ charge i a b ∧
      charge i a b ≤ (chargeVia Directed.hi i a b : ℝ) := by
  obtain ⟨lo,hi⟩ := Directed.bounds (centerRatio i a b)
  unfold charge chargeVia
  push_cast
  constructor <;> linarith

noncomputable def gain (s : Size) : ℝ :=
  (s.slots.map fun x => charge x.i x.a x.b).sum +
    charge 0 (6-s.width) (6+s.width) - log 2 / 6

def gainVia (L R : ℚ → ℚ) (s : Size) : ℚ :=
  (s.slots.map fun x => chargeVia L x.i x.a x.b).sum +
    chargeVia L 0 (6-s.width) (6+s.width) - R 2 / 6

def gainLo := gainVia Directed.lo Directed.hi
def gainHi := gainVia Directed.hi Directed.lo

theorem gain_bounds (s : Size) : (gainLo s : ℝ) ≤ gain s ∧ gain s ≤ (gainHi s:ℝ) := by
  unfold gain gainLo gainHi gainVia
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,rat_sum]
  have h := Directed.bounds 2
  rw [Rat.cast_ofNat] at h
  constructor
  · exact sub_le_sub (add_le_add (map_bound s.slots (fun x _ => (charge_bounds x.i x.a x.b).1))
      (charge_bounds _ _ _).1) (div_le_div_of_nonneg_right h.2 (by norm_num))
  exact sub_le_sub (add_le_add (map_bound s.slots (fun x _ => (charge_bounds x.i x.a x.b).2))
    (charge_bounds _ _ _).2) (div_le_div_of_nonneg_right h.1 (by norm_num))

def BandChecks (s : Size) (C : Calibration) : Prop :=
  0 ≤ gainLo s ∧ (C.height:ℚ) ≤ factor * (gainLo s - denominator s) ∧
  (1:ℚ)/100 + 5*Directed.hi 2 + 3*Directed.hi 3/2 + 3*totalMass s < 28*5/6

instance (s : Size) (C : Calibration) : Decidable (BandChecks s C) := by
  unfold BandChecks
  infer_instance

end ErdosWoods.Comparison.Four.Spectral
