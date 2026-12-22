import OrdersConvolutionDigits
import OrdersTemperature

/-!
# Enhanced temperatures on correcting digits

An affine profile over the residue coefficients and an enhanced profile
on the prefix discrepancies imply the same enhancement on every correcting
digit. Lower-index contributions can always be subtracted at the required
temperature.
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

def word (y : ℕ → Signal W F) : Signal W (ℕ → F) := fun i v j => y j i v

structure Gradient (p : Digit D F N) (W : World L) (I : Sector) (C β J : ℝ)
    (x : Signal W D) (y : ℕ → Signal W F) : Prop where
  boost : 0 ≤ J
  step : J ≤ β
  data (j : ℕ) : Warm W I (C-β*j) (y j)
  error (j : ℕ) : j < N → Warm W I (C-β*j+J)
    (fun i v => p.residual (x i v) (word y i v) j)

namespace Gradient

variable (g : Gradient p W I C β J x y)
include g

theorem slope : 0 ≤ β := g.boost.trans g.step

theorem earlier {i j : ℕ} (h : i < j) : C-β*j+J ≤ C-β*i := by
  have hi : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left hi g.slope,g.step]

theorem lifted {j : ℕ} (h : j < N) :
    Warm W I (C-β*j+J) (fun i v => p.delta (x i v) (word y i v) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    apply Warm.recover p.embed p.inj
    have he : ∀ i < j, Warm W I (C-β*j+J)
        (fun a v => p.front j (p.part (x a v) (word y a v) i)) := by
      intro i hi
      have hw := ((g.data i).cool (g.earlier hi)).map (p.term i)
      have hδ := ((ih i hi (hi.trans h)).cool
        (le_trans (g.earlier hi) (le_add_of_nonneg_right g.boost))).map (p.term i)
      exact (hw.add hδ).map (p.front j)
    have hs := Warm.sum (T:=fun i a v => p.front j (p.part (x a v) (word y a v) i))
      (A:=Finset.range j) (fun i hi => he i (Finset.mem_range.mp hi))
    convert (g.error j h).sub hs using 1
    funext i v
    simp only [Pi.sub_apply,Finset.sum_apply,p.delta_eq _ _ h]

theorem low (j : ℕ) :
    Warm W I (C-β*j) (fun i v => p.term j (y j i v)) :=
  (g.data j).map (p.term j)

theorem raised {j : ℕ} (h : j < N) :
    Warm W I (C-β*j+J) (fun i v => p.term j (p.delta (x i v) (word y i v) j)) :=
  (g.lifted h).map (p.term j)

theorem piece {j : ℕ} (h : j < N) :
    Warm W I (C-β*j) (fun i v => p.part (x i v) (word y i v) j) :=
  (g.low j).add ((g.raised h).cool (le_add_of_nonneg_right g.boost))

end Gradient
#print axioms Gradient.lifted
end Digit
end ErdosWoods.Comparison.Orders.Tree
