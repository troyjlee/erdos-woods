import SpectralReverseFlag
import SpectralPriority

/-!
# Resolve each lifted pivot into original rows of sufficient order
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Lift
open Finset NumberField Real Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows Pairing rho)
open scoped Classical
variable {I β E : Type} [Fintype I] [Fintype β] [LinearOrder β]
  [Field E] [NumberField E] {N : β → ℕ} {Y : I → Column N → 𝓞 E}
  {q : I → ℕ} {o : Column N → ℕ} {M : β → Pairing (𝓞 E)} {d : 𝓞 E}
  (F : Lift Y q o M d) {j : β} {a : ℕ}

omit [NumberField E] in
theorem resolve (ha : 0 < a) (k : Column N) (h : a ≤ o k) :
    ∃ w : I → 𝓞 E, (∀ i, q i < a → w i = 0) ∧
      ∀ l, F.U k l = ∑ i, w i * Y i l := by
  let A := F.layer a ha
  let b := A.e.symm ⟨k,h⟩
  let w (i : I) := if hi : a ≤ q i then A.C b ⟨i,hi⟩ else 0
  refine ⟨w,fun i hi => by simp [w,hi.not_ge],fun l => ?_⟩
  rw [← sum_subset (s₁:=univ.filter fun i => a ≤ q i) (subset_univ _) (fun i hi hh => by
    have hn : ¬ a ≤ q i := fun h' => hh (mem_filter.mpr ⟨hi,h'⟩)
    simp [w,hn])]
  rw [sum_subtype _ (by simp : ∀ i, i ∈ univ.filter (fun i => a ≤ q i) ↔ a ≤ q i)]
  have he := A.row b l
  simp only [b,Equiv.apply_symm_apply] at he
  exact he.trans (sum_congr rfl fun i _ => by simp [w,i.property,b])

omit [NumberField E] in
theorem resolve_combination (ha : 0 < a) (u : Rows (N j) → 𝓞 E)
    (h : ∀ k, o ⟨j,k⟩ < a → u k = 0) :
    ∃ w : I → 𝓞 E, (∀ i, q i < a → w i = 0) ∧
      ∀ l, ∑ k, u k * F.U ⟨j,k⟩ l = ∑ i, w i * Y i l := by
  have ht (k : Rows (N j)) :
      ∃ w : I → 𝓞 E, (∀ i, q i < a → w i = 0) ∧
        ∀ l, u k * F.U ⟨j,k⟩ l = ∑ i, w i * Y i l := by
    by_cases hk : o ⟨j,k⟩ < a
    · exact ⟨0,fun _ _ => rfl,fun l => by simp [h k hk]⟩
    obtain ⟨w,hw,he⟩ := F.resolve ha ⟨j,k⟩ (le_of_not_gt hk)
    exact ⟨fun i => u k * w i,fun i hi => by simp [hw i hi],
      fun l => by simp only [he,Finset.mul_sum,mul_assoc]⟩
  choose w hw he using ht
  refine ⟨fun i => ∑ k, w k i,fun i hi => sum_eq_zero (fun k _ => hw k i hi),fun l => ?_⟩
  simp only [he,Finset.sum_mul]
  exact sum_comm

#print axioms resolve_combination

end ErdosWoods.Comparison.Orders.Filtration.Lift
