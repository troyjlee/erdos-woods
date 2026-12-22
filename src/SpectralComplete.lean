import SpectralBases
import SpectralLiftVolume

/-!
# Applying a final coordinate change only to the selected factor
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Matrix Finset Sum
open scoped Classical
variable {E X ι κ γ J : Type} [Field E] [Fintype ι] [Fintype γ] [Fintype J]
  {A : Scene E X ι} {B : Scene E X κ} {q : X → γ → ℕ} {r : X → J → ℕ}
  {w : AbsoluteValue E ℝ} {a : ℝ}

namespace Process
variable (D : Move A B (fun _ _ => False)) (F : Process (blank E X) A q r)

theorem supply_bound (h : F.Bounded w a) : F.supply.Bounded w a :=
  Move.Bounded.rename h _ _ _

def outer (D : Move A B (fun _ _ => False)) (r : X → J → ℕ) (g : J → ℤ) :
    Move (A.pair (packets E r)) (B.pair (packets E r)) (prior g) :=
  (D.pair (Move.identity (packets E r) (fun _ _ => False))).weaken (by
    rintro (i|i) (j|j) h <;> contradiction)

theorem respects (g : J → ℤ) : Move.Respects (prior g) (outer D r g) := by
  intro x i j k l hj he hl
  have h₁ : position g i = position g j := by
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact (hj rfl).elim
    · exact (hj rfl).elim
    · change (1 : Matrix J J E) i j ≠ 0 at hj
      rw [show i = j from by_contra fun h => hj (one_apply_ne h)]
      rfl
  have h₂ : position g k = position g l := by
    rcases k with k|k <;> rcases l with l|l
    · rfl
    · exact (hl rfl).elim
    · exact (hl rfl).elim
    · change (1 : Matrix J J E) k l ≠ 0 at hl
      rw [show k = l from by_contra fun h => hl (one_apply_ne h)]
      rfl
  unfold prior
  rw [h₁,← h₂]
  exact he

def complete : Move (packets E q) (B.pair (packets E r)) (prior F.grade) :=
  F.supply.trans (outer D r F.grade) (respects D F.grade)

theorem complete_L : (complete D F).L = F.supply.L * fromBlocks D.L 0 0 1 := rfl

theorem complete_volume (x : X) (j : ℕ) :
    ((complete D F).T x).volume j ^ 2 = (D.T x).volume j ^ 2 := by
  have h : ((outer D r F.grade).T x).volume j = (D.T x).volume j := by
    change ((D.T x).pair (Adapted.identity E (r x))).volume j = _
    rw [Adapted.volume_pair,Adapted.volume_identity,mul_one]
  rw [complete,Move.volume_trans,h,mul_pow,F.unit_supply x j,mul_one]

#print axioms complete_volume
end Process
end ErdosWoods.Comparison.Orders.Filtration
