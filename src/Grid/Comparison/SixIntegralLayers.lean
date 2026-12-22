module

public import Grid.Comparison.SixIntegralSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A combined two-channel integral on the inner interval

The order-two minor controls the sum of the two channels there.
No individual estimate on either channel inside that interval is
needed to compare the integral with a reference function.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set MeasureTheory

theorem WeightIntegrable.restrict {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : WeightIntegrable f a b) (h₁ : a ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ b) :
    WeightIntegrable f c d := by
  apply IntervalIntegrable.mono_set hf
  rw [uIcc_of_le h₂, uIcc_of_le (h₁.trans (h₂.trans h₃))]
  exact Icc_subset_Icc h₁ h₃

theorem WeightIntegrable.split {f : ℝ → ℝ} {a b c : ℝ}
    (hf : WeightIntegrable f a c) (hab : a ≤ b) (hbc : b ≤ c) :
    weightIntegral f a c = weightIntegral f a b + weightIntegral f b c :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.restrict le_rfl hab hbc) (hf.restrict hab hbc le_rfl)).symm

/-- Endpoints have zero mass, so pivot tests on the open interval suffice. -/
theorem weightIntegral_mono_open {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : WeightIntegrable f a b) (hg : WeightIntegrable g a b)
    (le : ∀ z ∈ Ioo a b, f z ≤ g z) : weightIntegral f a b ≤ weightIntegral g a b :=
  intervalIntegral.integral_mono_on_of_le_Ioo hab hf hg fun _ hz =>
    div_le_div_of_nonneg_right (le _ hz) (sq_nonneg _)

namespace Size

def mainSlot : Slot := ⟨1,0⟩

theorem main_cons (s : Size) : s.slots = mainSlot :: s.slots.tail := by
  simp [slots,List.range_succ_eq_map,mainSlot]

theorem main_mem (s : Size) : mainSlot ∈ s.slots := by
  rw [s.main_cons]
  exact List.mem_cons_self

theorem main_not_tail (s : Size) : mainSlot ∉ s.slots.tail := by
  simp [slots,List.range_succ_eq_map,mainSlot]

theorem inner_bounds (s : Size) :
    1 ≤ 6-(s.width:ℝ) ∧ 6-(s.width:ℝ) ≤ 6+s.width ∧ 6+(s.width:ℝ) ≤ 11 := by
  have lo := s.width_real.1
  have hi : (s.width:ℝ) < 3 := by exact_mod_cast (by linarith [s.width_bounds.2] : s.width < 3)
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

def ordinaryIntegral (s : Size) (F : Slot → ℝ → ℝ) : ℝ :=
  (s.slots.map fun x => weightIntegral (F x) x.a x.b).sum

def layers (s : Size) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) : ℝ :=
  weightIntegral (F mainSlot) 1 (6-s.width) + s.inner G +
  weightIntegral (F mainSlot) (6+s.width) 11 +
  (s.slots.tail.map fun x => weightIntegral (F x) x.a x.b).sum

def AtOne (s : Size) (x : Slot) (z : ℝ) : Prop :=
  z ∈ Icc (x.a:ℝ) x.b ∧ (x = mainSlot → z ≤ 6-s.width ∨ 6+s.width ≤ z)

def InOne (s : Size) (x : Slot) (z : ℝ) : Prop :=
  z ∈ Ioo (x.a:ℝ) x.b ∧ (x = mainSlot → z < 6-s.width ∨ 6+s.width < z)

theorem InOne.atOne {s : Size} {x : Slot} {z : ℝ} (hz : s.InOne x z) :
    s.AtOne x z :=
  ⟨Ioo_subset_Icc_self hz.1, fun eq => (hz.2 eq).imp le_of_lt le_of_lt⟩

structure Integrable (s : Size) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) : Prop where
  ordinary : ∀ x ∈ s.slots, WeightIntegrable (F x) x.a x.b
  second : WeightIntegrable G (6-s.width) (6+s.width)

variable {s : Size} {F F' : Slot → ℝ → ℝ} {G G' : ℝ → ℝ}

theorem Integrable.first (h : s.Integrable F G) :
    WeightIntegrable (F mainSlot) 1 11 := by
  simpa [mainSlot,Slot.a,Slot.b] using h.ordinary mainSlot s.main_mem

theorem Integrable.of_continuous (h : ∀ x ∈ s.slots, Continuous (F x)) (h' : Continuous G) :
    s.Integrable F G := by
  constructor
  · intro x hx
    obtain ⟨ha,hb⟩ := Slot.real_edges hx
    exact .of_continuous ha hb.le (h x hx)
  · exact .of_continuous (by linarith [s.inner_bounds.1]) s.inner_bounds.2.1 h'

theorem layers_mono_open (h : s.Integrable F G) (h' : s.Integrable F' G')
    (one : ∀ x ∈ s.slots, ∀ z, s.InOne x z → F x z ≤ F' x z)
    (two : ∀ z ∈ Ioo (6-(s.width:ℝ)) (6+s.width), G z ≤ G' z) :
    s.layers F G ≤ s.layers F' G' := by
  obtain ⟨l,m,r⟩ := s.inner_bounds
  have loc : ∀ z ∈ Ioo (1:ℝ) 11, z < 6-s.width ∨ 6+s.width < z →
      F mainSlot z ≤ F' mainSlot z := by
    intro z hz site
    exact one _ s.main_mem _ ⟨by simpa [mainSlot,Slot.a,Slot.b] using hz, fun _ => site⟩
  unfold layers
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · apply weightIntegral_mono_open l (h.first.restrict le_rfl l (m.trans r))
      (h'.first.restrict le_rfl l (m.trans r))
    exact fun z hz => loc z ⟨hz.1,hz.2.trans_le (m.trans r)⟩ (.inl hz.2)
  · exact weightIntegral_mono_open m h.second h'.second two
  · apply weightIntegral_mono_open r (h.first.restrict (l.trans m) r le_rfl)
      (h'.first.restrict (l.trans m) r le_rfl)
    exact fun z hz => loc z ⟨(l.trans m).trans_lt hz.1,hz.2⟩ (.inr hz.1)
  · apply map_bound
    intro x hx
    have mem : x ∈ s.slots := by rw [s.main_cons]; exact List.mem_cons_of_mem _ hx
    apply weightIntegral_mono_open (Slot.real_edges mem).2.le (h.ordinary _ mem) (h'.ordinary _ mem)
    exact fun z hz => one _ mem z ⟨hz, fun eq => False.elim (s.main_not_tail (eq ▸ hx))⟩

theorem layers_mono (h : s.Integrable F G) (h' : s.Integrable F' G')
    (one : ∀ x ∈ s.slots, ∀ z, s.AtOne x z → F x z ≤ F' x z)
    (two : ∀ z ∈ Icc (6-(s.width:ℝ)) (6+s.width), G z ≤ G' z) :
    s.layers F G ≤ s.layers F' G' :=
  layers_mono_open h h' (fun x hx z hz => one x hx z hz.atOne)
    (fun z hz => two z (Ioo_subset_Icc_self hz))

theorem layers_eq (h : WeightIntegrable (F mainSlot) 1 11) (s : Size) (G : ℝ → ℝ) :
    s.layers F G = s.ordinaryIntegral F - s.inner (F mainSlot) + s.inner G := by
  obtain ⟨l,m,r⟩ := s.inner_bounds
  have decomp := h.split l (m.trans r)
  rw [(h.restrict l (m.trans r) le_rfl).split m r] at decomp
  have eq : weightIntegral (F mainSlot) mainSlot.a mainSlot.b =
      weightIntegral (F mainSlot) 1 11 := by simp [mainSlot,Slot.a,Slot.b]
  unfold ordinaryIntegral
  rw [s.main_cons,List.map_cons,List.sum_cons,eq,decomp]
  unfold layers inner
  ring

theorem layers_add (s : Size) (h : WeightIntegrable (F mainSlot) 1 11)
    (hh : WeightIntegrable G (6-s.width) (6+s.width)) :
    s.layers F (fun z => F mainSlot z + G z) = s.ordinaryIntegral F + s.inner G := by
  obtain ⟨l,m,r⟩ := s.inner_bounds
  rw [layers_eq h]
  unfold inner
  rw [weightIntegral_add (h.restrict l m r) hh]
  ring

theorem layers_deficit (s : Size) (h : WeightIntegrable (F mainSlot) 1 11)
    (hh : WeightIntegrable G (6-s.width) (6+s.width)) :
    s.layers F (fun z => 2 * F mainSlot z - G z) = s.integrate F - s.inner G := by
  obtain ⟨l,m,r⟩ := s.inner_bounds
  rw [layers_eq h,integrate_eq]
  change _ = s.ordinaryIntegral F + s.inner (F mainSlot) - _
  unfold inner
  rw [weightIntegral_sub ((h.restrict l m r).const_mul _) hh,weightIntegral_const_mul]
  ring

end Size
end ErdosWoods.Comparison.Four.Spectral
