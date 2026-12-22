import SelectedRead

/-!
# Integrating the requested pivot rows over one period

The main slot uses three adjacent intervals. Everywhere else a slot
has just one active interval. Folding at the powers of p preserves
the Haar integral, with a factor p^(-i) on the i-th copy.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral Finset
open scoped Classical

variable {s : Size} {p : Nat.Primes} {b : Bool} {i : ℕ} {u v z : ℝ} {x : Slot}

open Set MeasureTheory

theorem Total.window {a b c d : ℝ} {f : ℝ → ℝ}
    (h : WeightIntegrable f a b) (h₁ : c ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ d) :
    Total c d (fun z => if z ∈ Ico a b then f z else 0) (weightIntegral f a b) := by
  have hcd := h₁.trans (h₂.trans h₃)
  have he : (fun z => (if z ∈ Ico a b then f z else 0) / z^2) =
      (Ico a b).indicator (fun z => f z / z^2) := by
    funext z
    simp only [Set.indicator]
    split <;> simp
  refine ⟨?_,?_⟩
  · unfold WeightIntegrable at *
    rw [he,intervalIntegrable_iff_integrableOn_Ico_of_le hcd,
      integrableOn_indicator_iff measurableSet_Ico,inter_eq_self_of_subset_left
      (Ico_subset_Ico h₁ h₃)]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le h₂).mp h
  · rw [weightIntegral,he,intervalIntegral.integral_of_le hcd,← integral_Ico_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right
      (Ico_subset_Ico h₁ h₃),integral_Ico_eq_integral_Ioc,weightIntegral,
      intervalIntegral.integral_of_le h₂]

variable (s : Size) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ)

theorem main_piece (z : ℝ) :
    pieceValue s Size.mainSlot z F G =
      (if z ∈ Ico 1 (6-(s.width:ℝ)) then F Size.mainSlot z else 0) +
      (if z ∈ Ico (6-(s.width:ℝ)) (6+s.width) then G z else 0) +
      (if z ∈ Ico (6+(s.width:ℝ)) 11 then F Size.mainSlot z else 0) := by
  have hb := s.inner_bounds
  simp only [pieceValue,layersAt,true_and,Set.mem_Ico,show Size.mainSlot.a = 1 by rfl,
    show Size.mainSlot.b = 11 by rfl,Nat.cast_one,Nat.cast_ofNat]
  split_ifs <;> first | simp <;> done | grind

variable {s F G} {d : ℝ}

theorem main_total (h : s.Integrable F G) (hd : 11 ≤ d) :
    Total 1 d (fun z => pieceValue s Size.mainSlot z F G)
      (weightIntegral (F Size.mainSlot) 1 (6-s.width) + s.inner G +
        weightIntegral (F Size.mainSlot) (6+s.width) 11) := by
  obtain ⟨a,b,c⟩ := s.inner_bounds
  have h₁ := Total.window (h.first.restrict le_rfl a (b.trans c)) le_rfl a
    (b.trans (c.trans hd))
  have h₂ := Total.window h.second a b (c.trans hd)
  have h₃ := Total.window (h.first.restrict (a.trans b) c le_rfl) (a.trans b) c hd
  exact ((h₁.add h₂).add h₃).replace fun z => (main_piece s F G z).symm

theorem read_total (h : s.Integrable F G) (hd : (limit s:ℝ) ≤ d) :
    Total 1 d (fun z => ∑ b : Bool, read s b z F G) (s.layers F G) := by
  have hmain : 11 ≤ d := le_trans (by exact_mod_cast
    (show 11 ≤ limit s by unfold limit; omega)) hd
  have ht (x : Slot) (hx : x ∈ s.slots.tail) :
      Total 1 d (fun z => pieceValue s x z F G) (weightIntegral (F x) x.a x.b) := by
    have mem : x ∈ s.slots := List.mem_of_mem_tail hx
    have ne : x ≠ Size.mainSlot := fun he => s.main_not_tail (he ▸ hx)
    obtain ⟨a,b,c⟩ := slot_edges mem
    simpa only [pieceValue,layersAt,ne,false_and,ite_false,ite_true] using
      Total.window (h.ordinary x mem) a b (c.trans hd)
  refine ((main_total h hmain).add
    (Total.list s.slots.tail (fun x z => pieceValue s x z F G)
      (fun x => weightIntegral (F x) x.a x.b) ht)).replace fun z => ?_
  rw [read_sum,s.main_cons,List.map_cons,List.sum_cons,List.tail_cons]

theorem readAt_total (s : Size) (p : Nat.Primes) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ)
    (h : s.Integrable F G) :
    Total 1 p.val (fun u => ∑ i ∈ range 10, ∑ b : Bool, readAt s p b i u F G / (p.val:ℝ)^i)
      (s.layers F G) := by
  have h0 : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.one_le
  have hh : (limit s:ℝ) ≤ (p.val:ℝ)^10 := by exact_mod_cast ten s p
  have ht := read_total h hh
  rw [← pow_zero (p.val:ℝ)] at ht
  refine (Total.fold h0 0 10 ht).replace fun u => ?_
  simp only [readAt,add_zero,Finset.sum_div]

end ErdosWoods.Comparison.Orders.Haar
