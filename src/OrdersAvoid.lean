import OrdersFlow

/-!
# Choosing independent periods

When a new period is added, each joint frequency forbids at most one
prime. No statement about algebraic independence of logarithms is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}
variable [Fintype ι] {Y : Type} [Nonempty Y] (w : Y → ℝ)
    (Q : ι → Y → Prop)

omit [Nonempty Y] in
/-- Each frequency removes at most one possible new value. -/
private theorem candidates (a : ι) (f : (ι → Mode m) → ℝ)
    (ha : ∀ s : Finset ℝ, s.card ≤ (2*m+1)^Fintype.card ι →
      ∃ y, Q a y ∧ w y ≠ 0 ∧ w y ∉ s) :
    ∃ y, Q a y ∧ ∀ j, tone (j a)/w y + f j = 0 → j a = center m ∧ f j = 0 := by
  let bad (j : ι → Mode m) := -(tone (j a))/f j
  obtain ⟨y,hy,hz,hb⟩ := ha (univ.image bad) (card_image_le.trans (by
    simp [Mode]))
  refine ⟨y,hy,fun j hj => ?_⟩
  have ht : tone (j a) = -f j * w y := (div_eq_iff hz).mp (eq_neg_of_add_eq_zero_left hj)
  have hf : f j = 0 := by
    by_contra hn
    refine hb (mem_image.mpr ⟨j,mem_univ _,?_⟩)
    rw [show bad j = _ from rfl,div_eq_iff hn,ht]
    ring
  exact ⟨(silent _).mp (by simp [ht,hf]),hf⟩

theorem choose_independent (m : ℕ)
    (ha : ∀ a, ∀ s : Finset ℝ, s.card ≤ (2*m+1)^Fintype.card ι →
      ∃ y, Q a y ∧ w y ≠ 0 ∧ w y ∉ s) :
    ∃ f : ι → Y, (∀ i, Q i (f i)) ∧ Independent (fun i => w (f i)) m := by
  have parts (A : Finset ι) :
      ∃ f : ι → Y, (∀ i ∈ A, Q i (f i)) ∧ ∀ j : ι → Mode m,
        ∑ i ∈ A, tone (j i)/w (f i) = 0 → ∀ i ∈ A, j i = center m := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.ofNonempty,by simp⟩
    | @insert a A hA ih =>
      obtain ⟨f,hf,hg⟩ := ih
      obtain ⟨y,hy,hz⟩ := candidates w Q a
        (fun j => ∑ i ∈ A, tone (j i)/w (f i)) (ha a)
      let g (i : ι) := if i = a then y else f i
      have ga : g a = y := by simp [g]
      have gf (i) (hi : i ∈ A) : g i = f i :=
        ite_eq_right (fun e : i = a => hA (e ▸ hi))
      refine ⟨g,fun i hi => ?_,fun j hj i hi => ?_⟩
      · rcases mem_insert.mp hi with rfl|h
        · rwa [ga]
        · rw [gf i h]; exact hf i h
      rw [sum_insert hA,ga,sum_congr rfl
        (g:=fun i => tone (j i)/w (f i)) (fun i hi => by rw [gf i hi])] at hj
      obtain ⟨hc,hr⟩ := hz j hj
      rcases mem_insert.mp hi with rfl|h
      · exact hc
      exact hg j hr i h
  obtain ⟨f,hf,hg⟩ := parts univ
  exact ⟨f,fun i => hf i (mem_univ i),fun j hj => funext fun i => hg j hj i (mem_univ _)⟩

#print axioms choose_independent
end ErdosWoods.Comparison.Orders.Tree.Phase
