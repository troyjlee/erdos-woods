import SpectralPadding

/-!
# Restriction of order requests using one comparison

Within a component the relative order of the two inputs is fixed,
so all four operations have zero archimedean cost. Two apply to
a source and two apply to a sink.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)
variable (S : Set X) (up : Bool) {c : X → X → ℝ}

theorem band (x : X) (i : ι) :
    strip P x i ≤ R.wanted x i ∧ R.wanted x i ≤ full (P:=P) x i := by
  rw [R.selected,strip,full]
  have h := R.cap (P.site x) i
  have hl : R.L (P.site x) i ≤ R.H (P.site x) i := R.between _ _
  split_ifs <;> omega

theorem trim_on {x : X} (hx : x ∈ S) (i : ι) :
    (R.trim S).wanted x i = R.wanted x i := by
  rw [selected,selected]
  simp [trim,hx]

theorem high_on {x : X} (hx : x ∈ S) (i : ι) :
    (R.highPad S).wanted x i = full (P:=P) x i := by
  rw [selected]
  simp [highPad,full,hx]

theorem low_on {x : X} (hx : x ∈ S) (i : ι) :
    (R.lowPad S).wanted x i = strip P x i := by
  rw [selected]
  simp [lowPad,strip,hx]

theorem high_off {x : X} (hx : x ∉ S) (i : ι) :
    (R.highPad S).wanted x i = (R.trim S).wanted x i := by
  rw [selected,selected]
  simp [highPad,trim,hx]

theorem low_off {x : X} (hx : x ∉ S) (i : ι) :
    (R.lowPad S).wanted x i = (R.trim S).wanted x i := by
  rw [selected,selected]
  simp [lowPad,trim,hx]

theorem all_at (x : X) (i : ι) :
    (allHigh P).wanted x i = full (P:=P) x i := by
  rw [selected]
  simp [allHigh,full]

theorem comparison {a b l h : X → ι → ℕ}
    (onS : ∀ x ∈ S, ∀ i, a x i ≤ b x i ∧ a x i = l x i ∧ b x i = h x i)
    (offS : ∀ x ∉ S, ∀ i, b x i ≤ a x i ∧ b x i = l x i ∧ a x i = h x i) :
    Separated S a b ∧ small a b = l ∧ large a b = h := by
  refine ⟨⟨fun x hx i => (onS x hx i).1,fun x hx i => (offS x hx i).1⟩,?_,?_⟩
  · funext x i
    by_cases hx : x ∈ S
    · exact (min_eq_left (onS x hx i).1).trans (onS x hx i).2.1
    · exact (min_eq_right (offS x hx i).1).trans (offS x hx i).2.1
  · funext x i
    by_cases hx : x ∈ S
    · exact (max_eq_right (onS x hx i).1).trans (onS x hx i).2.2
    · exact (max_eq_left (offS x hx i).1).trans (offS x hx i).2.2

theorem mask_low :
    Separated S (R.trim S).wanted (mask P S) ∧
    small (R.trim S).wanted (mask P S) = R.clipped S false ∧
    large (R.trim S).wanted (mask P S) = (R.highPad S).wanted := by
  apply comparison
  · intro x hx i
    rw [trim_on _ _ hx,high_on _ _ hx]
    simpa [clipped,mask,full,hx] using (R.band x i).2
  · intro x hx i
    rw [high_off _ _ hx]
    simpa [clipped,mask,strip,hx] using ((R.trim S).band x i).1

theorem mask_high :
    Separated Sᶜ (R.trim S).wanted (mask P Sᶜ) ∧
    small (R.trim S).wanted (mask P Sᶜ) = (R.lowPad S).wanted ∧
    large (R.trim S).wanted (mask P Sᶜ) = R.clipped S true := by
  apply comparison
  · intro x hx i
    rw [low_off _ _ hx]
    simpa [clipped,mask,full,show x ∉ S from hx] using ((R.trim S).band x i).2
  · intro x hx i
    have ht : x ∈ S := by simpa using hx
    rw [trim_on _ _ ht,low_on _ _ ht]
    simpa [clipped,mask,strip,ht] using (R.band x i).1

theorem unmask_low :
    Separated Sᶜ (R.clipped S false) (R.lowPad S).wanted ∧
    small (R.clipped S false) (R.lowPad S).wanted = strip P ∧
    large (R.clipped S false) (R.lowPad S).wanted = (R.trim S).wanted := by
  apply comparison
  · intro x hx i
    rw [low_off _ _ hx]
    simpa [clipped,strip,show x ∉ S from hx] using ((R.trim S).band x i).1
  · intro x hx i
    have ht : x ∈ S := by simpa using hx
    rw [trim_on _ _ ht,low_on _ _ ht]
    simpa [clipped,ht] using (R.band x i).1

theorem unmask_high :
    Separated S (R.clipped S true) (R.highPad S).wanted ∧
    small (R.clipped S true) (R.highPad S).wanted = (R.trim S).wanted ∧
    large (R.clipped S true) (R.highPad S).wanted = (allHigh P).wanted := by
  apply comparison
  · intro x hx i
    rw [trim_on _ _ hx,high_on _ _ hx,all_at]
    simpa [clipped,hx] using (R.band x i).2
  · intro x hx i
    rw [high_off _ _ hx,all_at]
    simpa [clipped,full,hx] using ((R.trim S).band x i).2

#print axioms unmask_high
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
