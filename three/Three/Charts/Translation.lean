import Three.Charts.Order

/-!
# Error of a translated factor

Following P.M11847, we bound the two intersections using the lengths
of the expressions in this comparison. The shift is unchanged when
the width of the outer box changes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w403962.w300987 (w440872 w303583)
open Arithmetic (OriginBound)

namespace Test
variable (a : Test T w)

variable (L : LatticeData T s.base k dp w ε)


private theorem free {U V : L.𝔏} (h : U ≤ V) :
    L.w899098 a.r a.f U V ≤ 0 := by
  simpa [w919496.rel, inf_eq_left.mpr h] using L.w101339 a.r a.mem a.f a.fmem U V

theorem translated (h : Bounded T s.base k) (hd : s.δ ≤ 1) (he : 0 ≤ ε) :
    L.w899098 a.r a.f (value s L.val true a.flag) (value s L.val false a.shifted) ≤
      7*w*ε := by
  let M : w689164 (Atom T) := G.w816080.M T.dep s.base
  let O : w689164 (Atom T) := Scale.v129527 T.dep s
  let Y : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base (a.r.z,true) {a.f.ϖ} a.r.θ)
  let Z : w689164 (Atom T) :=
    .atom (G.w816080.w305471 T.dep s.base 0 {a.f.ϖ} (a.f.g + a.r.θ))
  have ok : ((M ⊓ Y) ⊔ O).v783589 (Regular T k (some a.r.z)) := a.flag_ok h hd
  have oz : ((M ⊓ Z) ⊔ O).v783589 (Regular T k none) := a.shift_ok h hd
  have hmo : w756867 (M ⊓ Y) + w756867 O ≤ w := by
    change w756867 (expand T s true a.flag) ≤ w
    rw [count a.card,show w756867 a.flag = 1 from rfl, mul_one]
    exact a.width
  have hmz : w756867 M + w756867 Z ≤ w := by
    have b : w756867 M + w756867 Z + w756867 O ≤ w := by
      change w756867 (expand T s false a.shifted) ≤ w
      rw [count a.card,show w756867 a.shifted = 1 from rfl,mul_one]
      exact a.width
    exact (Nat.le_add_right _ _).trans b
  have c₁ : L.io ((M ⊓ Y).eval L.val) (O.eval L.val) ≤ 3*w*ε :=
    (w614095 L).w953413 he (some a.r.z) (M ⊓ Y) O ok.1 ok.2 hmo
  have c₂ : L.io (M.eval L.val) (Z.eval L.val) ≤ 3*w*ε :=
    (w614095 L).w953413 he none M Z oz.1.1 oz.1.2 hmz
  have direct : L.w899098 a.r a.f (Y.eval L.val) (Z.eval L.val) ≤ ε :=
    L.con _ a.mem _ a.fmem
  let R := M.eval L.val ⊓ Y.eval L.val
  let S := M.eval L.val ⊓ Z.eval L.val
  let P := S ⊔ O.eval L.val
  have join := L.w315026 _ a.mem _ a.fmem (M ⊓ Y) O P
  have meet := L.w144267 _ a.mem _ a.fmem M Z R
  have tri := L.w699220 _ a.mem _ a.fmem R S P
  have via := L.w699220 _ a.mem _ a.fmem R (Y.eval L.val) (Z.eval L.val)
  have f₁ := a.free L (show O.eval L.val ≤ P from le_sup_right)
  have f₂ := a.free L (show S ≤ P from le_sup_left)
  have f₃ := a.free L (show R ≤ M.eval L.val from inf_le_left)
  have f₄ := a.free L (show R ≤ Y.eval L.val from inf_le_right)
  have one : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from le_trans (by decide) a.width)
  have ew := le_mul_of_one_le_left he one
  change L.w899098 a.r a.f (R ⊔ O.eval L.val) P ≤ 7*w*ε
  simp only [w689164.w148012] at c₁ join
  dsimp only [R,S] at *
  linarith only [join,meet,tri,via,f₁,f₂,f₃,f₄,c₁,c₂,direct,ew]

#print axioms translated
end Test
end ErdosWoods.Three.Charts
