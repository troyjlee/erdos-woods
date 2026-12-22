module

public import Grid.Comparison.SixIntegralLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating first and second pivot lower bounds

On a band of order 2i+1 the first pivot is bounded below by h
times the triangular profile. In the inner interval, fitting the
two pivots together leaves a single deficit from the second local
coefficient. Credits are additive on each pivot and thus double
on this interval.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set

theorem pivot_one {h c z : ℝ} {i : ℕ} (hh : 0 ≤ h)
    (hc : (2*(i:ℝ)+1)*h ≤ c) :
    h*pivot i z ≤ min (z*h/6/2) (c-z*h/6/2) := by
  unfold pivot
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left
      (min_le_left (z/12) (2*(i:ℝ)+1-z/12)) hh]
  · linarith only [hc,mul_le_mul_of_nonneg_left
      (min_le_right (z/12) (2*(i:ℝ)+1-z/12)) hh]

theorem pivot_two {h c z b d : ℝ} (hh : 0 ≤ h) (hc : h ≤ c) (hbd : b ≤ d) :
    min (2*h*pivot 0 z) b ≤ min (z*h/6) (min d (2*c-z*h/6)) := by
  have h₁ := pivot_one (z := z) (i := 0) hh (c := c) (by simpa using hc)
  rw [le_min_iff] at h₁
  refine le_min ((min_le_left _ _).trans ?_) (le_min ((min_le_right _ _).trans hbd)
    ((min_le_left _ _).trans ?_)) <;> linarith only [h₁.1,h₁.2]

def shortage (h b z : ℝ) : ℝ := 2*h*pivot 0 z - min (2*h*pivot 0 z) b

theorem continuous_shortage (h b : ℝ) : Continuous (shortage h b) := by
  unfold shortage pivot
  fun_prop

def benchmark (h : ℝ) (u : Slot → ℝ) (x : Slot) (z : ℝ) := h*pivot x.i z + u x

theorem continuous_benchmark (h : ℝ) (u : Slot → ℝ) (x : Slot) :
    Continuous (benchmark h u x) :=
  (continuous_const.mul (continuous_pivot x.i)).add continuous_const

theorem Size.integrate_add (s : Size) {F G : Slot → ℝ → ℝ}
    (hf : ∀ x ∈ s.slots, WeightIntegrable (F x) x.a x.b)
    (hg : ∀ x ∈ s.slots, WeightIntegrable (G x) x.a x.b) :
    s.integrate (fun x z => F x z + G x z) = s.integrate F + s.integrate G := by
  have hi : ∀ A : Slot → ℝ → ℝ, (∀ x ∈ s.slots, WeightIntegrable (A x) x.a x.b) →
      WeightIntegrable (A ⟨1,0⟩) (6-s.width) (6+s.width) := by
    intro A ha
    have h : WeightIntegrable (A ⟨1,0⟩) 1 11 := by
      simpa [Size.mainSlot,Slot.a,Slot.b] using ha _ s.main_mem
    exact h.restrict s.inner_bounds.1 s.inner_bounds.2.1 s.inner_bounds.2.2
  have map : (s.slots.map fun x => weightIntegral (fun z => F x z + G x z) x.a x.b) =
      s.slots.map fun x => weightIntegral (F x) x.a x.b + weightIntegral (G x) x.a x.b :=
    List.map_congr_left fun x hx => weightIntegral_add (hf x hx) (hg x hx)
  simp only [integrate_eq,inner]
  rw [map,List.sum_map_add,weightIntegral_add (hi F hf) (hi G hg)]
  ring

theorem Size.integrate_benchmark (s : Size) (h : ℝ) (u : Slot → ℝ) :
    s.integrate (benchmark h u) =
      h*(gain s + log 2 / 6) + s.integrate (fun x _ => u x) := by
  unfold benchmark
  rw [s.integrate_add (F := fun x z => h * pivot x.i z) (G := fun x _ => u x),
    s.integrate_const_mul h (fun x => pivot x.i),s.integrate_pivot]
  · exact fun x hx => .of_continuous (Slot.real_edges hx).1 (Slot.real_edges hx).2.le
      (continuous_const.mul (continuous_pivot x.i))
  · exact fun x hx => .of_continuous (Slot.real_edges hx).1 (Slot.real_edges hx).2.le
      continuous_const

structure PivotBounds (s : Size) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ)
    (h : ℝ) (u : Slot → ℝ) (b : ℝ) : Prop where
  integrable : s.Integrable F G
  one : ∀ x ∈ s.slots, ∀ z, s.InOne x z → h*pivot x.i z + u x ≤ F x z
  two : ∀ z ∈ Ioo (6-(s.width:ℝ)) (6+s.width),
    min (2*h*pivot 0 z) b + 2*u Size.mainSlot ≤ G z

namespace PivotBounds
variable {s : Size} {F : Slot → ℝ → ℝ} {G : ℝ → ℝ} {h b : ℝ} {u : Slot → ℝ}

/-- Pointwise pivot valuations, with the local coefficients allowed to vary. -/
theorem of_min (hi : s.Integrable F G) (hh : 0 ≤ h)
    (one : ∀ x ∈ s.slots, ∀ z, s.InOne x z →
      ∃ c : ℝ, (2*(x.i:ℝ)+1)*h ≤ c ∧ min (z*h/6/2) (c-z*h/6/2) + u x ≤ F x z)
    (two : ∀ z ∈ Ioo (6-(s.width:ℝ)) (6+s.width),
      ∃ c d : ℝ, h ≤ c ∧ b ≤ d ∧
        min (z*h/6) (min d (2*c-z*h/6)) + 2*u Size.mainSlot ≤ G z) :
    PivotBounds s F G h u b := by
  refine ⟨hi, ?_, ?_⟩
  · intro x hx z hz
    obtain ⟨c,hc,le⟩ := one x hx z hz
    exact (add_le_add_left (pivot_one hh hc) _).trans le
  · intro z hz
    obtain ⟨c,d,hc,hd,le⟩ := two z hz
    exact (add_le_add_left (pivot_two hh hc hd) _).trans le

theorem lower (bounds : PivotBounds s F G h u b) :
    h*gain s + s.integrate (fun x _ => u x) - s.inner (shortage h b) ≤
      s.layers F G - h*(log 2 / 6) := by
  have H : s.Integrable (benchmark h u)
      (fun z => 2 * benchmark h u Size.mainSlot z - shortage h b z) :=
    .of_continuous (fun x _ => continuous_benchmark _ _ _)
      ((continuous_const.mul (continuous_benchmark _ _ _)).sub (continuous_shortage _ _))
  have below := Size.layers_mono_open H bounds.integrable bounds.one (by
    intro z hz
    have heq : 2 * benchmark h u Size.mainSlot z - shortage h b z =
        min (2*h*pivot 0 z) b + 2*u Size.mainSlot := by
      unfold benchmark shortage
      change 2 * (h*pivot 0 z + _) - _ = _
      ring
    rw [heq]
    exact bounds.two z hz)
  have hint : WeightIntegrable (shortage h b) (6-s.width) (6+s.width) :=
    .of_continuous (by linarith [s.inner_bounds.1]) s.inner_bounds.2.1 (continuous_shortage _ _)
  rw [s.layers_deficit H.first hint,s.integrate_benchmark] at below
  linarith only [below]

end PivotBounds
end ErdosWoods.Comparison.Four.Spectral
