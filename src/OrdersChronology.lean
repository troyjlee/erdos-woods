import OrdersFaceIdentity

/-! # The ordered schedule for a word of letters -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

def active (n h : ℕ) : Finset (Fin n) :=
  univ.filter fun l => l.val < h

@[simp] theorem mem_active : a ∈ active n h ↔ a.val < h := by simp [active]

def levels (n h : ℕ) := (List.finRange n).take h

theorem levels_pairwise : (levels n h).Pairwise (· < ·) := by
  apply List.Pairwise.take
  rw [List.pairwise_iff_getElem]
  exact fun i j _ _ h => by simpa using h

@[simp] theorem mem_levels : a ∈ levels n h ↔ a.val < h := by
  rw [levels,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [←he,List.getElem_take,List.getElem_finRange]
    exact (lt_min_iff.mp (by simpa using hi : i < min h n)).1
  · intro ha
    refine ⟨a.val,by simp [ha],?_⟩
    ext
    simp

@[simp] theorem toFinset_levels : (levels n h).toFinset = active n h := by
  ext
  simp

def timeline (symbol : α → Fin (k+1)) (pick : Fin n → Fin c) (h : ℕ) (row : Fin n → α) :
    Track n c k := (levels n h).map fun a => (a,pick a,symbol (row a))

omit [DecidableEq α] [Fintype α] in
theorem chronological : (timeline symbol pick h row).legal := by
  rw [Track.legal,timeline,List.pairwise_map]
  exact levels_pairwise

omit [DecidableEq α] [Fintype α] in
theorem within_stage {i : Turn n c k} (hi : i ∈ timeline symbol pick h row) :
    i.1.val < h := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  exact mem_levels.mp ha

omit [DecidableEq α] [Fintype α] in
theorem scheduled (ha : a ∈ active n h) :
    (a,pick a,symbol (row a)) ∈ timeline symbol pick h row :=
  List.mem_map.mpr ⟨a,mem_levels.mpr (mem_active.mp ha),rfl⟩

omit [DecidableEq α] [Fintype α] in
theorem timeline_next (a : Fin n) (d : Fin c) :
    timeline symbol (Function.update pick a d) (a.val+1) row =
      timeline symbol pick a.val row ++ [(a,d,symbol (row a))] := by
  have hh : a.val < (List.finRange n).length := by simp
  have he : (List.finRange n)[a.val] = a := by ext;simp
  rw [timeline,timeline,levels,levels,List.take_succ_eq_append_getElem hh,
    List.map_append,he,List.map_singleton,Function.update_self]
  refine congrArg (· ++ _) (List.map_congr_left fun b hb => ?_)
  have hne : b ≠ a := ne_of_lt (mem_levels.mp hb)
  rw [Function.update_of_ne hne]

omit [DecidableEq α] [Fintype α] in
theorem finite_timeline (symbol : α → Fin (k+1)) (u v : Fin n → Fin c)
    (hu : ∀ a, a ∈ active n h → u a = v a) :
    timeline symbol u h = timeline symbol v h := by
  funext row
  exact List.map_congr_left fun a ha => by rw [hu a (mem_active.mpr (mem_levels.mp ha))]

#print axioms timeline_next
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
