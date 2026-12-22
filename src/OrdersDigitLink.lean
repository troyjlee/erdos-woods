import OrdersSecants

/-!
# Coupled leaf digits

A high tap on a digit difference allows the initial gradient to
use independent field coordinates. The digits need not coincide
in the ambient product alphabet.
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


theorem linked {n : ℕ} (boost : 0 ≤ J) (step : J ≤ β) (top : C+J ≤ H)
    (hx : Warm W I (C-β*n+J) x)
    (hy : ∀ i < n, Warm W I (C-β*i) (y i))
    (read : ∀ i < n, Warm W I H ((fun a v => p.readDigit (x a v) i) - y i))
    (late : ∀ i, n ≤ i → y i = 0) :
    Gradient p W I C β J x y := by
  let e : ℕ → Signal W F := fun i =>
    if i<n then (fun a v => p.readDigit (x a v) i) - y i else 0
  have he (i) : Warm W I H (e i) := by
    rcases lt_or_ge i n with hi|hi
    · simpa only [e, ite_eq_left hi] using read i hi
    · simp only [e,ite_eq_right hi.not_gt]
      exact Warm.const 0
  have bound (i : ℕ) : C-β*i+J ≤ H := by
    linarith [mul_nonneg (boost.trans step) (Nat.cast_nonneg (α:=ℝ) i)]
  have g : Gradient p W I C β J x (fun i => e i + y i) := by
    apply start boost step hx
    · exact fun i hi => ((he i).cool (by linarith [bound i])).add (hy i hi)
    · intro i hi; simp [e,hi]
    · intro i hi; simp [e,hi.not_gt,late i hi]
  refine ⟨boost,step,fun i => ?_,fun i hi => ?_⟩
  · convert (g.data i).sub ((he i).cool (by linarith [bound i])) using 1
    abel
  · convert (g.error i hi).add (((he i).cool (bound i)).map p.embed) using 1
    funext a v
    simp only [residual,word,Pi.add_apply,map_add]
    abel

#print axioms linked
end Digit

def vector {U : Type} [Zero U] {n : ℕ} (y : Signal W (Fin n → U)) (j : ℕ) :
    Signal W U := if h : j<n then fun i v => y i v ⟨j,h⟩ else 0

theorem vector_lo {U : Type} [Zero U] {n : ℕ} (y : Signal W (Fin n → U))
    (j : Fin n) : vector y j = fun i v => y i v j := by simp [vector]

theorem vector_hi {U : Type} [Zero U] {n : ℕ} (y : Signal W (Fin n → U))
    {j : ℕ} (h : n ≤ j) : vector y j = 0 := dite_eq_right h.not_gt

end ErdosWoods.Comparison.Orders.Tree
