import SelectedActive

/-!
# Turning the endpoint table into the actual two possible orders
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral Finset
open scoped Classical

variable {s : Size} {p : Nat.Primes} {b : Bool} {i : ℕ} {u v z : ℝ} {x : Slot}

def layersAt (s : Size) (x : Slot) (z : ℝ) : ℕ :=
  if x = Size.mainSlot ∧ z ∈ Set.Ico (6-(s.width:ℝ)) (6+s.width) then 2 else 1

theorem sum_hits {R : Type*} [AddCommMonoid R] (s : Size) (b : Bool) (z : ℝ) (g : Slot → R) :
    (s.slots.map (fun x => if hit s b z x then g x else 0)).sum =
      (lookup s b z).elim 0 g := by
  rw [← List.sum_toFinset _ (slots_nodup s)]
  cases h : lookup s b z with
  | none =>
    exact sum_eq_zero fun x _ => ite_eq_right (lookup_none.mp h x)
  | some x =>
    have hx := lookup_some.mp h
    rw [sum_eq_single_of_mem x (List.mem_toFinset.mpr hx.1),ite_eq_left hx]
    · rfl
    · exact fun y _ hy => ite_eq_right (fun ht => hy (hit_unique ht hx))

private theorem cell_main (s : Size) (z : ℝ) :
    ((s.partition Size.mainSlot).map (fun I => cell I z)).sum =
      if z ∈ Set.Ico (1:ℝ) 11 then layersAt s Size.mainSlot z else 0 := by
  have small : s.ticks ≤ 120 := by cases s <;> decide
  have tick : (s.ticks:ℝ)/20 = s.width := by cases s <;> norm_num [Size.ticks,Size.width]
  have ht : ((120-s.ticks:ℕ):ℝ)/20 = 6-s.width := by
    rw [Nat.cast_sub small]
    push_cast
    linarith
  have hu : ((120+s.ticks:ℕ):ℝ)/20 = 6+s.width := by
    push_cast
    linarith
  have bounds := s.inner_bounds
  simp only [Size.partition,Size.mainSlot, and_self,ite_true,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,cell,ht,hu,layersAt,true_and, Set.mem_Ico]
  norm_num
  split_ifs <;> first | rfl | grind

theorem partition_order (s : Size) (x : Slot) (z : ℝ) :
    ((s.partition x).map (fun I => cell I z)).sum =
      if z ∈ Set.Ico (x.a:ℝ) x.b then layersAt s x z else 0 := by
  by_cases h : x.k = 1 ∧ x.i = 0
  · have hs : x = Size.mainSlot := by cases x; exact congrArg₂ Slot.mk h.1 h.2
    rw [hs,cell_main]
    norm_num [Size.mainSlot,Slot.a,Slot.b]
  · have ne : x ≠ Size.mainSlot := fun he => h (he ▸ ⟨rfl,rfl⟩)
    simp [Size.partition,h,cell,layersAt,ne]

theorem order_lookup (s : Size) (b : Bool) (z : ℝ) :
    order s b z = (lookup s b z).elim 0 (fun x => layersAt s x z) := by
  rw [← sum_hits]
  unfold order column
  suffices ∀ A : List Slot, (∀ x ∈ A, x ∈ s.slots) →
      (((A.filter (fun x => x.k == power b)).flatMap s.partition).map
        (fun I => cell I z)).sum =
      (A.map (fun x => if hit s b z x then layersAt s x z else 0)).sum from
    this _ (fun _ h => h)
  intro A h
  induction A with
  | nil => simp
  | cons x A ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    by_cases hk : x.k = power b
    · simp only [List.filter_cons,beq_iff_eq,hk,ite_true,List.flatMap_cons,List.map_append,
        List.sum_append,ih,partition_order,List.map_cons,List.sum_cons,hit,hx,true_and]
    · simp only [List.filter_cons,beq_iff_eq,hk,ite_false,ih,List.map_cons,List.sum_cons,
        hit,hx,true_and,false_and,zero_add]

theorem multiplicity_active (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ) :
    multiplicity s p b i u =
      (active s p b i u).elim 0 (fun x => layersAt s x ((p.val:ℝ)^i*u)) :=
  order_lookup s b _

theorem multiplicity_zero_iff : multiplicity s p b i u = 0 ↔ active s p b i u = none := by
  rw [multiplicity_active]
  cases active s p b i u <;> simp [layersAt]
  split <;> decide

theorem multiplicity_le_two (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ) :
    multiplicity s p b i u ≤ 2 := by
  rw [multiplicity_active]
  cases active s p b i u <;> simp [layersAt]
  split <;> decide

theorem multiplicity_two_iff :
    multiplicity s p b i u = 2 ↔ active s p b i u = some Size.mainSlot ∧
      (p.val:ℝ)^i*u ∈ Set.Ico (6-(s.width:ℝ)) (6+s.width) := by
  rw [multiplicity_active]
  cases active s p b i u <;> simp [layersAt]

open OAI.NumberTheory.Beal.Jets in
theorem packet_le_two {K : Type} [Field K] (s : Size) (p : Nat.Primes)
    (j : Bool ≃ (K →+* ℂ_[p])) (hu : 1 ≤ u) (k : OAI.NumberTheory.Beal.Jets.Slot p K) :
    (packet s p j u).count k ≤ 2 := by
  obtain ⟨i,σ⟩ := k
  obtain ⟨b,rfl⟩ := j.surjective σ
  rw [packet_count s p j i hu b]
  exact multiplicity_le_two ..

end ErdosWoods.Comparison.Orders.Haar
