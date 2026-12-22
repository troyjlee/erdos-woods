import OrdersSpectrum

/-!
# Four-price inequality for the carry argument

The two midpoint inequalities have one common nonzero-gradient
reading. All nuisance charges cancel, including the coupling price
and the affine slope of the drives.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]


theorem twice_cost {R S T : Reading L A} (e : Read.Interp (1/2) R T S) :
    S.cost + S.cost ≤ R.cost + T.cost := by
  have h := e.cost (by constructor <;> norm_num)
  have g := add_le_add h h
  rwa [add_add_add_comm, ← add_smul, ← add_smul,
    show (1 - (1:ℝ)/2) + (1-1/2) = 1 by norm_num,
    show (1:ℝ)/2+1/2=1 by norm_num, one_smul,one_smul] at g

theorem four_prices {E C D U V F Y : Asymptotic u} {K m : ℝ}
    (mid : C+C ≤ F+U) (low : D+D ≤ C+V)
    (center : E + Asymptotic.const u (c*K) + Y ≤ D)
    (upper : U ≤ E+Asymptotic.const u ((2*(2*c)+h)*K-2*(2*c)*m))
    (reverse : V ≤ E+Asymptotic.const u (h*K-(-(2*c))*m)) :
    Y+Y+(Y+Y) ≤ F-E+Asymptotic.const u (3*h*K) := by
  have h₁ := (add_le_add center center).trans (low.trans (add_le_add le_rfl reverse))
  have h₂ := add_le_add h₁ h₁
  rw [add_add_add_comm C, add_comm (C+C)] at h₂
  have h₃ := h₂.trans (add_le_add le_rfl (mid.trans (add_le_add le_rfl upper)))
  have eq : (h*K-(-(2*c))*m) + (h*K-(-(2*c))*m) + ((2*(2*c)+h)*K-2*(2*c)*m) =
      c*K+c*K+(c*K+c*K)+3*h*K := by ring
  have ha := congrArg (Asymptotic.const u) eq
  simp only [map_add] at ha
  apply le_of_add_le_add_left (a:=E+E+(E+E)+
    (Asymptotic.const u (c*K)+Asymptotic.const u (c*K)+
      (Asymptotic.const u (c*K)+Asymptotic.const u (c*K))))
  convert h₃ using 1
  · abel
  · have hb := congrArg (fun x => E+E+E+F+x) ha
    convert hb.symm using 1 <;> abel

#print axioms four_prices
end ErdosWoods.Comparison.Orders.Tree
