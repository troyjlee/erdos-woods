import SelectedCascadeBlock

/-!
# Accumulate several lists before applying the simultaneous price rule
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal Real
open WindowPrice Cone
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {X : Type} [Finite X] {A : Env X}
    {κ c : ℝ} {T : Test E A}

def Funded (hk : 0 < κ) (T : Test E A) (c : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (B : J → Block E A), (∑ j, (B j).test hk) = T ∧
    (∑ j, (B j).fee) ≤ c

namespace Funded
variable {hk : 0 < κ}

theorem allowance [Nonempty X] {P : WindowPrice.System E}
    (h : Funded hk T c) (hp : Rule P) : Allowance P κ T c := by
  obtain ⟨J,i,B,rfl,hb⟩ := h
  exact (hp B hk).mono hb

theorem mono (h : Funded hk T c) {d : ℝ} (hd : c ≤ d) : Funded hk T d := by
  obtain ⟨J,i,B,rfl,hb⟩ := h
  exact ⟨J,i,B,rfl,hb.trans hd⟩

theorem sum {ι : Type} [Fintype ι] {W : ι → Test E A} {p : ι → ℝ}
    (h : ∀ i, Funded hk (W i) (p i)) :
    Funded hk (∑ i, W i) (∑ i, p i) := by
  unfold Funded at h
  choose J f B hT hc using h
  let : ∀ i, Fintype (J i) := f
  refine ⟨Σ i, J i,inferInstance,fun j => B j.1 j.2,?_,?_⟩
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => hT i
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hc i

theorem zero (hk : 0 < κ) : Funded hk (0 : Test E A) 0 := by
  exact ⟨Empty,inferInstance,Empty.elim,by simp,by simp⟩

#print axioms sum
end Funded
end ErdosWoods.Comparison.Orders.Cascade
