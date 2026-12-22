import OrdersMixedDescent

/-!
# Initialization of discrepancy propagation at the leaves
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I : Sector} {a : Angle} {s t H C J γ β : ℝ}

namespace Digit
variable {F D : Type} [Field F] [CommRing D] {N : ℕ} {p : Digit D F N}
variable {x w : Signal W D} {y z : ℕ → Signal W F}


theorem start {n : ℕ} (boost : 0 ≤ J) (step : J ≤ β)
    (hx : Warm W I (C-β*n+J) x)
    (hy : ∀ i < n, Warm W I (C-β*i) (y i))
    (read : ∀ i < n, y i = fun a v => p.readDigit (x a v) i)
    (late : ∀ i, n ≤ i → y i = 0) :
    Gradient p W I C β J x y := by
  refine ⟨boost,step,fun i => ?_,fun j hj => ?_⟩
  · rcases lt_or_ge i n with hi|hi
    · exact hy i hi
    · rw [late _ hi]; exact Warm.const 0
  · rcases lt_or_ge j n with ht|ht
    · have hw : Warm W I (C-β*j+J)
          (∑ i ∈ Finset.range j, fun a v => p.front j (p.term i (y i a v))) := by
        refine Warm.sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hcast : (i:ℝ) + 1 ≤ j := by exact_mod_cast hi
        exact ((hy i (hi.trans ht)).cool
          (show C-β*j+J ≤ C-β*i by linarith [mul_le_mul_of_nonneg_left hcast (boost.trans step)])).map (fun u => p.front j (p.term i u))
      convert hw using 1
      funext a v
      rw [show p.residual (x a v) (word y a v) j =
        p.residual (x a v) (p.readDigit (x a v)) j by simp [residual,word,read j ht],
        p.read_front _ hj]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [read i ((Finset.mem_range.mp hi).trans ht)]
    · have le : C-β*j+J ≤ C-β*n+J := by
        linarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ j by exact_mod_cast ht)
          (boost.trans step)]
      convert (hx.cool le).map (p.front j) using 1
      funext a v
      simp [residual,word,late j ht]

#print axioms start
end Digit
end ErdosWoods.Comparison.Orders.Tree
