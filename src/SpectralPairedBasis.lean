import SpectralMeasuredZero
import OrdersTensorPivots

/-!
# A unimodular completion for a reverse test

The auxiliary block is first. Its row depths decrease in the dual order.
The second block stays at its floor. All its pivots are the original ones.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Paired
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (U : Matrix R R (𝓞 K)) (S : R → ℝ) (h : R → ℝ) (H : ℝ)

def key (x : R ⊕ R) : Rᵒᵈ ⊕ₗ R := toLex (Sum.map OrderDual.toDual id x)

abbrev order (R : Type) [LinearOrder R] : LinearOrder (R ⊕ R) :=
  LinearOrder.lift' key (by
    intro i j he
    exact (Sum.map_injective.mpr ⟨OrderDual.toDual.injective,Function.injective_id⟩)
      (congrArg ofLex he))

def prior (i : R ⊕ R) : Finset (R ⊕ R) :=
  letI := order R
  earlier i

def extend : Matrix (R ⊕ R) (R ⊕ R) (𝓞 K) :=
  fromBlocks 1 U 0 1

def scales : R ⊕ R → ℝ := Sum.elim (fun _ => 1) S
def depth : R ⊕ R → ℝ := Sum.elim (fun i => H - h i) (fun _ => 0)
def credits (q : R → ℕ) : R ⊕ R → ℕ := Sum.elim (fun _ => 0) q

omit [LinearOrder R] [Fintype R] in
theorem scales_pos (hs : ∀ i, 0 < S i) : ∀ i, 0 < scales S i := by
  rintro (i | i)
  · exact one_pos
  · exact hs i

omit [Fintype R] in
theorem sorted (hs : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H) :
    ∀ i k, key i ≤ key k → depth h H k ≤ depth h H i := by
  rintro (i|i) (k|k) hk
  · have ha : k ≤ i := (Sum.Lex.inl_le_inl_iff (α:=Rᵒᵈ) (β:=R) (a:=OrderDual.toDual i)
      (b:=OrderDual.toDual k)).mp hk
    exact sub_le_sub_left (hs ha) _
  · exact sub_nonneg.mpr (hr i).2
  · exact False.elim (Sum.Lex.not_inr_le_inl (α:=Rᵒᵈ) (β:=R)
      (a:=OrderDual.toDual k) (b:=i) hk)
  · exact le_rfl

omit [NumberField K] in
theorem determinant : (extend U).det = 1 := by
  rw [extend,det_fromBlocks_zero₂₁,det_one,one_mul]

omit [NumberField K] [Fintype R] in
theorem bounded {d : ℝ} (hd : 1 ≤ d) (hu : Short U d) : Short (extend U) d := by
  have hd' : 0 ≤ d := zero_le_one.trans hd
  intro σ i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases e : i = j <;> simp [extend,one_apply,e,hd,hd']
  · exact hu σ i j
  · simpa [extend] using hd'
  · by_cases e : i = j <;> simp [extend,one_apply,e,hd,hd']

#print axioms determinant
#print axioms sorted

end ErdosWoods.Comparison.Orders.Metric.Paired
