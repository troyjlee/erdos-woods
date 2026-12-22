import OrdersDigitGradient

/-!
# A filtered product at positive gradient

Every term other than the specified field coefficient is visible at
the increased height. Low-order terms have slack from the gradient.
For a term on the critical diagonal, one of its inputs is a correction.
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

variable [Finite D]
variable (g : Gradient p W a.left (C+γ) (2*β) (2*J) x y)
    (h : Gradient p W a.right (C+γ) (2*β) (2*J) w z)
variable (slack : 2*a.η*(C+2*J) ≤ γ)
include g h slack

private theorem covers {j k l : ℕ} (hj : j < N) (hk : k < N) (hl : l < N) :
    W.Has (Probe.mask (I:=a.all) a.mid 0 (up (C-β*j+J)))
      (fun i v => p.fault (x i v) (w i v) (word y i v) (word z i v) j k l) := by
  have hm (m : ℕ) (r : ℝ) (hr : r ≤ 2*J) : 2*a.η*(C-2*β*m+r) ≤ γ := by
    apply le_trans _ slack
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg g.slope (Nat.cast_nonneg (α:=ℝ) m)])
      (by have := a.pos; positivity)
  have h0 : 2*J ≥ 0 := g.boost
  have h1 : J ≤ β := by linarith [g.step]
  have hi := g.piece hk
  have hi' := g.raised hk
  have hs := g.low k
  have hh := h.piece hl
  have hh' := h.raised hl
  rw [show C+γ-2*β*k = C-2*β*k+0+γ by ring] at hi hs
  rw [show C+γ-2*β*l = C-2*β*l+0+γ by ring] at hh
  rw [show C+γ-2*β*k+2*J = C-2*β*k+2*J+γ by ring] at hi'
  rw [show C+γ-2*β*l+2*J = C-2*β*l+2*J+γ by ring] at hh'
  unfold fault
  by_cases low : k+l<j
  · simp only [ite_eq_left low]
    have hk' : (k:ℝ)+l+1 ≤ j := by exact_mod_cast low
    exact hi.combine hh (hm k _ h0) (hm l _ h0)
      (by linarith [mul_le_mul_of_nonneg_left hk' (show 0 ≤ β by linarith)]) (fun u v => p.front j (u*v))
  by_cases eq : k+l=j
  · simp only [ite_eq_right low,ite_eq_left eq]
    subst j
    exact (hi'.combine hh (hm k _ le_rfl) (hm l _ h0) (by push_cast; linarith)
      (fun u v => p.front (k+l) (u*v))).add
      (hs.combine hh' (hm k _ h0) (hm l _ le_rfl) (by push_cast; linarith)
        (fun u v => p.front (k+l) (u*v)))
  · simp only [ite_eq_right low,ite_eq_right eq]
    exact World.has_zero

theorem product_error {j : ℕ} (hj : j < N) :
    W.Has (Probe.mask (I:=a.all) a.mid 0 (up (C-β*j+J)))
      (fun i v => p.residual (x i v*w i v)
        (mix N (word y i v) (word z i v)) j) := by
  let T : ℕ → ℕ → Signal W D := fun k l i v =>
    p.fault (x i v) (w i v) (word y i v) (word z i v) j k l
  have he : W.Has (Probe.mask (I:=a.all) a.mid 0 (up (C-β*j+J)))
      (∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, T k l) :=
    World.has_sum fun k hk => World.has_sum fun l hl =>
      covers g h slack hj (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
  refine he.congr (Eventually.of_forall fun i => funext fun v => ?_)
  simp only [Finset.sum_apply,T,p.carry _ _ _ _ hj]

#print axioms product_error
end Digit
end ErdosWoods.Comparison.Orders.Tree
