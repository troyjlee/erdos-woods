import Three.Residue.EvenImage

/-!
# The combined background weight

The test has a smaller coefficient than the interpolation input. The
common upper-triangular basis change therefore preserves the background
of the filtration comparison.
-/

open Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w159237 w151609 w439512
variable {p : ℕ} [Fact p.Prime]

namespace Table
variable {W : w630197 p} [W.IsDense] {j : ℕ} {D : v873289 W}
  {η l : ℝ} {G : w583508 W j} {O : w787681 D η l G}
  (h : w080701.w478944 p η l) (hG : w767388 D η l j G)
open w188164

include h hG

theorem keep_mem {g : w234091 p j}
    (a : v099498 g 0 = v663444 0 + v663444 1) (b : v099498 g 1 = v663444 1)
    (c : v099498 g 2 = v663444 2 + v663444 3) (d : v099498 g 3 = v663444 3)
    {m n : ℝ≥0} (hm : m ≤ n) (hm₀ : m ≠ 0) (hn : n ≠ 0)
    {x y : W.M.F} (hx : w160238 G g (pos 0 2 m) x)
    (hy : w160238 G (origin p j) (pos 1 3 n) y) :
    x ⊞₂ y ∈ w996485 G (origin p j) := by
  have oddSame : v821188 W w509575 (origin p j) (pos 1 3 n) = v821188 W w509575 g (pos 1 3 n) := by
    rw [pos, w115140.w447330 _ (by decide : 1 ≠ 3) hn hn,
      w115140.w447330 _ (by decide : 1 ≠ 3) hn hn, b, d]
    rfl
  have align : v821188 W w509575 g (pos 0 2 m + pos 1 3 n) =
      v821188 W w509575 (origin p j) (pos 0 2 m + pos 1 3 n) := by
    rw [w137293,w137293 (g:=origin p j) (β:=pos 0 2 m),←oddSame,pos,pos,
      w115140.w447330 _ (by decide : 0 ≠ 2) hm₀ hm₀,
      w115140.w447330 _ (by decide : 0 ≠ 2) hm₀ hm₀,
      w115140.w447330 _ (by decide : 1 ≠ 3) hn hn, ←w658576, ←w658576, ←w658576]
    exact keep a c w236607 w291415 hm
  exact ((hx.box h hG (hy.congr h hG oddSame)).congr h hG align).v509008

end Table
end ErdosWoods.Three.Residue
