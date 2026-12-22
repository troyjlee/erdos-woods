import SpectralCommonAverage
import SpectralDecouple

/-!
# A common auxiliary price for different original alphabets
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y} {T : Reading L B}
  {J : Type} [Fintype J] {P Q : ℝ → Reading L B}

  [Nonempty J] {X : J → Type} [∀ c, Fintype (X c)] [∀ c, Nonempty (X c)]
  {A : ∀ c, Env (X c)}
  {F G : ∀ c, Reading L ((A c).prod B)}
  {S : ∀ c, Reading L (A c)} {R : J → ℝ → Reading L B}
  (hmain : ∀ c, Middle (F c) (G c) ((S c).left (fun _ => B) ⊔ T.right (fun _ => A c)))
  (he : ∀ c, Earned (F c) (G c) (R c 1))
  (hadj : ∀ c, Adjustable T (R c))

include hmain he hadj

theorem polarize :
    (∑ c, ((S c).cost + (Adjustable.combined T R).cost)) +
      (∑ c, ((S c).cost + (Adjustable.combined T R).cost)) ≤
    ∑ c, ((F c).cost + (G c).cost) := by
  have ha : (∑ c, ((S c).cost + (Adjustable.combined T R).cost)) ≤
      ∑ c, ((S c).cost + (T ⊔ R c 1).cost) := by
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add le_rfl (Adjustable.joint_cost R hadj)
  refine (add_le_add ha ha).trans ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have h := (he c).price (hmain c)
  have g := add_le_add h h
  rwa [add_add_add_comm ((1-(1/2:ℝ)) • (F c).cost), ← add_smul, ← add_smul,
    show (1 - (1:ℝ)/2) + (1-1/2) = 1 by norm_num,
    show (1:ℝ)/2+1/2=1 by norm_num, one_smul,one_smul] at g

theorem polarize_sweep {Z : Reading L B} {d : Asymptotic u}
    (hsweep : Z.cost ≤ (Adjustable.combined T R).cost + d) :
    (∑ c, ((S c).cost + Z.cost - d)) + (∑ c, ((S c).cost + Z.cost - d)) ≤
    ∑ c, ((F c).cost + (G c).cost) := by
  have ha : (∑ c, ((S c).cost + Z.cost - d)) ≤
      ∑ c, ((S c).cost + (Adjustable.combined T R).cost) := by
    refine sum_le_sum fun c _ => ?_
    rw [add_sub_assoc]
    exact add_le_add le_rfl (sub_le_iff_le_add.mpr hsweep)
  exact (add_le_add ha ha).trans (polarize hmain he hadj)

#print axioms polarize_sweep

end ErdosWoods.Comparison.Orders.Tree.Polar
