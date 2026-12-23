import Three.Residue.Table
import Three.Residue.Outshift

/-!
# The two projections on an independent table

The even labels carry the requested pair of flags. The original and
translated inputs are computed in their own bases and assigned the same
background coefficient by the rectangular order on independent pairs.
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

abbrev pos (a b : ℕ) (c : ℝ≥0) := Finsupp.single a (c : ℝ) + Finsupp.single b (c : ℝ)
abbrev castPair (O : w787681 D η l G) (g : w234091 p j) (a b : ℕ) :=
  O.G' (v099498 g a) ⊞₂ O.G' (v099498 g b)
abbrev phys {G : w583508 W j} (q : w583508 W (j+1)) (c : ℝ≥0) (A : w131897 → ZMod (p ^ (j+1)) × ZMod (p ^ (j+1))) :=
  q (fun ω => (A ω).1) ⊞₂ c • G.up (j+1) (fun ω => (A ω).2)

include h hG
theorem neutral (O : w787681 D η l G) (g : w234091 p j) (a b : ℕ) (c : ℝ≥0) :
    O.Z.w543273 (c • castPair O g a b) :=
  O.Z.w338977.cone.smul c _ (O.Z.w338977.cone.box _
    (O.w223809 h hG (w479567 g a)) _ (O.w223809 h hG (w479567 g b)))

private theorem single_image (O : w787681 D η l G) (g : w234091 p j) (a b : ℕ) (c : ℝ≥0) :
    let Y := G.up (j+1)
    w160238 G g (pos a b c) (c • (Y (label g a) ⊞₂ Y (label g b))) ∧
    O.w779923 (c • (Y (label g a) ⊞₂ Y (label g b))) = c • castPair O g a b := by
  have x := w787681.w769052 h hG g a
  have y := w787681.w769052 h hG g b
  exact ⟨by simpa [pos, Finsupp.smul_single, smul_add] using (x.box h hG y).smul h hG c,
    by rw [O.w827884, O.w500710 h hG x.v509008 y.v509008]⟩

theorem same_shadow (O : w787681 D η l G) {g : w234091 p j}
    (a : v099498 g 0 = v663444 0 + v663444 1) (b : v099498 g 1 = v663444 1)
    (c : v099498 g 2 = v663444 2 + v663444 3) (d : v099498 g 3 = v663444 3)
    {m n : ℝ≥0} (hm : m ≤ n) :
    m • castPair O g 0 2 ⊞₂ n • castPair O (origin p j) 1 3 =
    m • castPair O (origin p j) 0 2 ⊞₂ n • castPair O (origin p j) 1 3 := by
  obtain ⟨u, v⟩ := single_image h hG O g 0 2 m
  obtain ⟨u₀,v₀⟩ := single_image h hG O (origin p j) 0 2 m
  obtain ⟨w,z⟩ := single_image h hG O (origin p j) 1 3 n
  have w' := (single_image h hG O g 1 3 n).1
  rw [label,label,b,d] at w'
  change w160238 G g (pos 1 3 n) (n • (G.up (j+1) (label (origin p j) 1) ⊞₂ G.up (j+1) (label (origin p j) 3))) at w'
  rw [← v, ← v₀, ← z, ← O.w500710 h hG u.v509008 w'.v509008,
    ← O.w500710 h hG u₀.v509008 w.v509008]
  exact congrArg O.w779923 (keep a c (hG.w649889 h j.le_succ).1 (hG.w649889 h j.le_succ).2.1 hm)

theorem even_image {m : ℝ≥0} {γ : ℝ → ℝ≥0} {q : w583508 W (j+1)}
    (hx : O.Lift m γ q) (g : w234091 p j)
    (h₀ : w135277 (v099498 g 0) 0 ≠ 0) :
    w160238 G g (pos 0 2 m) (phys (G:=G) q m (even g)) ∧
    O.w779923 (phys (G:=G) q m (even g)) =
      O.Z.F γ (w135277 (v099498 g 0)) ⊞₂ m • castPair O g 0 2 := by
  have x := hx.w414198 h hG g 0
  have y := (w787681.w769052 h hG g 2).smul h hG m
  have key := O.Z.w224517 hx.w740982 (w115140.w823771 0) (d := w135277 (v099498 g 0)) h₀
  have fo : ∀ a, w903466.w478944 (O.Z.F γ (w135277 (v099498 g 0))) (O.Z.H γ (Finsupp.lapply 0))
      (m • O.G' (v099498 g a)) := fun a =>
    (key.w584887 _).1 (((O.Z.w338977.cone.smul m _ (O.w223809 h hG (w479567 g a))).w740982 hx.w740982).2.2 _ _ (w115140.w823771 0) h₀)
  refine ⟨by simpa [pos, Finsupp.smul_single] using x.box h hG y, ?_⟩
  change O.w779923 (q (w864189 (v099498 g 0)) ⊞₂ m • G.up (j+1) (w864189 (v099498 g 2))) = _
  rw [O.w500710 h hG x.v509008 y.v509008, hx.w610311 h hG (w479567 g 0), O.w827884]
  change (m • O.G' _ ⊞₂ _) ⊞₂ m • O.G' (v099498 g 2) = _
  rw [castPair, w658576, w661912 _ (m • O.G' (v099498 g 2)),
    ← w903466.w478944.v084743 key (fo 2) (fo 0), w661912 (m • O.G' (v099498 g 2)), w661912]

end Table
end ErdosWoods.Three.Residue
