module

public import Grid.Comparison.SixIntegralPivot
public import Grid.Comparison.SixSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the two spectral columns

Each slot contributes one ordinary integral. The slot at (1,0)
contributes the inner interval a second time. This multiplicity gives
both the total pivot charge and the mass in the extraction savings.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set

def Size.inner (s : Size) (f : ℝ → ℝ) : ℝ :=
  weightIntegral f (6-s.width) (6+s.width)

def Slot.integrate (s : Size) (x : Slot) (f : ℝ → ℝ) : ℝ :=
  weightIntegral f x.a x.b + if x.k = 1 ∧ x.i = 0 then s.inner f else 0

def Size.integrate (s : Size) (f : Slot → ℝ → ℝ) : ℝ :=
  (s.slots.map fun x => x.integrate s (f x)).sum

variable {s : Size} {x : Slot}

theorem Size.inner_const (s : Size) (c : ℝ) :
    s.inner (fun _ => c) = c * mass2 s := extra_mass _ _

theorem Slot.real_edges (hx : x ∈ s.slots) :
    0 < (x.a:ℝ) ∧ (x.a:ℝ) < x.b := by
  obtain ⟨ha,hl,hr⟩ := edges hx
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hl.trans hr⟩

theorem Slot.integrate_const (hx : x ∈ s.slots) (c : ℝ) :
    x.integrate s (fun _ => c) = c * x.mass s := by
  have ⟨ha,hb⟩ := real_edges hx
  unfold integrate mass vol
  rw [weightIntegral_const ha hb.le, s.inner_const]
  split <;> push_cast <;> ring

/-- The extra band occurs exactly once in the list of slots. -/
theorem Size.integrate_eq (s : Size) (f : Slot → ℝ → ℝ) :
    s.integrate f =
      (s.slots.map fun x => weightIntegral (f x) x.a x.b).sum + s.inner (f ⟨1,0⟩) := by
  unfold integrate Slot.integrate
  rw [List.sum_map_add]
  congr 1
  simp [slots, List.range_succ_eq_map, Function.comp_def]

theorem Size.integrate_pivot (s : Size) :
    s.integrate (fun x => pivot x.i) = gain s + log 2 / 6 := by
  rw [integrate_eq]
  have h : (s.slots.map fun x => weightIntegral (pivot x.i) x.a x.b) =
      s.slots.map fun x => charge x.i x.a x.b :=
    List.map_congr_left fun _ hx => Slot.weight_pivot hx
  rw [h]
  change _ + s.inner (pivot 0) = _
  unfold gain inner
  rw [extra_pivot,sub_add_cancel]

theorem Size.integrate_rational (s : Size) (f : Slot → ℚ) :
    s.integrate (fun x _ => (f x:ℝ)) =
      ((s.slots.map fun x => x.mass s * f x).sum : ℝ) := by
  unfold integrate
  rw [rat_sum]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [x.integrate_const hx]
  push_cast
  exact mul_comm _ _

theorem Size.integrate_one (s : Size) :
    s.integrate (fun _ _ => 1) = totalMass s := by
  simpa [totalMass] using s.integrate_rational (fun _ => 1)

theorem Size.integrate_denominator (s : Size) :
    s.integrate (fun x _ => (x.i:ℝ)+x.k/12) = denominator s := by
  simpa [denominator] using s.integrate_rational fun x => x.i+x.k/12

theorem Size.integrate_saved (s : Size) (p e : ℕ) :
    s.integrate (fun x _ => (extraction x.mark p e:ℝ)) = saved s p e := by
  simpa [saved] using s.integrate_rational (fun x => extraction x.mark p e)

theorem Slot.integrate_const_mul (k : ℝ) (f : ℝ → ℝ) :
    x.integrate s (fun z => k * f z) = k * x.integrate s f := by
  unfold integrate Size.inner
  split <;> simp only [weightIntegral_const_mul] <;> ring

theorem Size.integrate_const_mul (s : Size) (k : ℝ) (f : Slot → ℝ → ℝ) :
    s.integrate (fun x z => k * f x z) = k * s.integrate f := by
  unfold integrate
  simp_rw [Slot.integrate_const_mul]
  rw [List.sum_map_mul_left]

end ErdosWoods.Comparison.Four.Spectral
