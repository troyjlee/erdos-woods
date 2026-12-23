import Three.Levels.Budget
import P.M20073
import Three.Residue.Sizes

/-!
# Level parameters for the two-term residue lift

This specializes the frame of §11 of Hexagon 2612.05329v1. Compared to
P.M14276 in Project 11, the dimension and height of the large level
are now ⌊t^60⌋ and J^(36/20).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

/-- We grant a larger dimension to both the initial and the
translated rows without changing the lift, the places or their maps. -/
def expanded (S : w361980 d 2) (J : ℝ) : w361980 d 2 :=
  { S with w128037 := max S.w128037 ⌊J ^ (19/40:ℝ)⌋₊
           w366885 := S.w366885.trans (le_max_left _ _) }

def frame (S : w361980 d 2) (J t : ℝ) (Q : ℕ) : w444176 d 2 where
  level := expanded S J
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (36 / 20 : ℝ)
  w544112 := t ^ 2
  w070873 := w227886 J t Q
  ρ := ⌊t ^ 60⌋₊
  ρ₀ := ⌊t ^ 54⌋₊
  k := 52428800 * Q ^ 66

variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ}

structure Parameters (S : w361980 d 2) (J t : ℝ) (Q : ℕ) : Prop where
  num : Budget S 51 J t
  sizes : S.sizes = w799146 J t Q
  coeff : S.w888671 = 2000
  ht : Residue.Oratorio J t
  hQ : 100 ≤ Q
  upper : Q ≤ 2^960
  prec : 1073741824 * (Q : ℝ)^33 ≤ t^3

end ErdosWoods.Three.Levels
