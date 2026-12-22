import OrdersLogCover

/-!
# Tiling the unpadded log frequency interval

One filler copy of each candidate cell is reserved in advance.
When a cell is marked its filler moves to the tail. All other cells
are occupied by their fillers in the original positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type}

theorem arrange (s : Finset ι) (f : ι → Band) :
    ∃ t : ι → ℝ, ∀ x ∈ Set.Ico 0 (∑ i ∈ s, (f i).len), ∃ i ∈ s,
      x ∈ Set.Ico (t i + log (f i).lo) (t i + log (f i).hi) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht⟩ := ih
    let w := ∑ i ∈ s, (f i).len
    let u := w - log (f a).lo
    refine ⟨fun i => if i = a then u else t i,?_⟩
    rintro z ⟨hz,h⟩
    rcases lt_or_ge z w with h'|h'
    · obtain ⟨i,hi,hy⟩ := ht z ⟨hz,h'⟩
      refine ⟨i,mem_insert_of_mem hi,?_⟩
      simpa only [ite_eq_right (show i ≠ a from fun he => ha (he ▸ hi))] using hy
    refine ⟨a,mem_insert_self ..,?_⟩
    rw [sum_insert ha,Band.len_eq] at h
    simp only [eq_self,ite_true]
    dsimp only [u,w] at *
    constructor <;> linarith only [h,h']

structure Mesh (ι : Type) [Fintype ι] where
  band (i : ι) : Band
  high : ℝ
  pos : 0 < high
  length : ∑ i, (band i).len = high
  fills : ∀ x ∈ Set.Ico 0 high, ∃ i, x ∈ Set.Ico (log (band i).lo) (log (band i).hi)

variable [Fintype ι]

namespace Mesh
variable (M : Mesh ι) (U : Finset ι) (J' : J → Band) (W : Finset J)

def payment := ∑ i ∈ U, (M.band i).len

theorem payment_nonneg : 0 ≤ M.payment U :=
  sum_nonneg fun i _ => (M.band i).len_pos.le

theorem payment_le : M.payment U ≤ M.high :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun i _ _ => (M.band i).len_pos.le)).trans_eq M.length

def room := M.high + M.payment U + ∑ j ∈ W, (J' j).len

theorem room_pos : 0 < M.room U J' W :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg M.pos (M.payment_nonneg U))
    (sum_nonneg fun _ _ => (J' _).len_pos.le)

def Beds (u : ι → ℝ) (w : J → ℝ) : Prop :=
  ∀ x ∈ Set.Ico 0 (M.room U J' W),
    (∃ i ∈ U, x ∈ Set.Ico (log (M.band i).lo) (log (M.band i).hi)) ∨
    (∃ i, x ∈ Set.Ico (u i + log (M.band i).lo) (u i + log (M.band i).hi)) ∨
    (∃ j ∈ W, x ∈ Set.Ico (w j + log (J' j).lo) (w j + log (J' j).hi))

theorem beds : ∃ u w, M.Beds U J' W u w := by
  obtain ⟨p,hp⟩ := arrange U M.band
  obtain ⟨r,hr⟩ := arrange W J'
  let u (i) := if i ∈ U then M.high + p i else 0
  let w (j) := M.high + M.payment U + r j
  refine ⟨u,w,?_⟩
  rintro x ⟨hx,h⟩
  rcases lt_or_ge x M.high with h'|h'
  · obtain ⟨i,hi⟩ := M.fills x ⟨hx,h'⟩
    by_cases hU : i ∈ U
    · exact Or.inl ⟨i,hU,hi⟩
    exact Or.inr (Or.inl ⟨i,by simpa only [u,ite_eq_right hU,zero_add] using hi⟩)
  rcases lt_or_ge x (M.high+M.payment U) with h''|h''
  · obtain ⟨i,hi,h₀,h₁⟩ := hp (x-M.high)
      ⟨sub_nonneg.mpr h',sub_lt_iff_lt_add'.mpr h''⟩
    refine Or.inr (Or.inl ⟨i,?_⟩)
    unfold u
    rw [ite_eq_left hi]
    constructor <;> linarith
  obtain ⟨j,hj,h₀,h₁⟩ := hr (x-(M.high+M.payment U))
    ⟨sub_nonneg.mpr h'',sub_lt_iff_lt_add'.mpr h⟩
  refine Or.inr (Or.inr ⟨j,hj,?_⟩)
  unfold w
  constructor <;> linarith

#print axioms beds
end Mesh
end ErdosWoods.Comparison.Orders.Tree.Tiling
