import Three.Charts.Translation

/-! # A single factor has error at most 10 W ε -/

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


theorem charged (h : Bounded T s.base k) (hd : s.δ ≤ 1) (he : 0 ≤ ε) (X : L.𝔏) :
    L.w899098 a.r a.f X (value s L.val false a.target) ≤
      dp a.r.z a.f.ϖ * (a.f.g*s.base.N) *
        (w919496.rel X (value s L.val false a.f.P) + w919496.rel X (value s L.val true a.flag))
      + 10*w*ε := by
  let P := value s L.val false a.f.P
  let O := value s L.val false a.shifted
  let K := value s L.val false a.target
  let Y := value s L.val true a.flag
  let c := dp a.r.z a.f.ϖ * (a.f.g*s.base.N)
  have bound : L.io P O ≤ 3*w*ε :=
    (w614095 L).w953413 he none (expand T s false a.f.P) (expand T s false a.shifted)
      (a.body_ok h hd) (a.shift_ok h hd) (a.pairs s (fun _ => 0) h.wf).2
  have trans : L.w899098 a.r a.f Y O ≤ 7*w*ε := a.translated L h hd he
  have sub := L.w699220 _ a.mem _ a.fmem X (P ⊓ O) K
  have free := L.w101339 _ a.mem _ a.fmem (P ⊓ O) K
  have inc : P ⊓ O ≤ K := a.body_le L.val s
  rw [show w919496.rel (P ⊓ O) K = 0 by simp [w919496.rel,inf_eq_left.mpr inc],mul_zero] at free
  have meet := L.w144267 _ a.mem _ a.fmem (expand T s false a.f.P) (expand T s false a.shifted) X
  change L.w899098 a.r a.f X (P ⊓ O) ≤ L.w899098 a.r a.f X P + L.w899098 a.r a.f X O + L.io P O at meet
  have tri := L.w699220 _ a.mem _ a.fmem X Y O
  have below := L.w101339 _ a.mem _ a.fmem X P
  have above := L.w101339 _ a.mem _ a.fmem X Y
  change L.w899098 a.r a.f X K ≤ c * (w919496.rel X P + w919496.rel X Y) + 10*w*ε
  dsimp only [c]
  rw [mul_add]
  linarith only [sub,free,meet,tri,below,above,bound,trans]

#print axioms charged
end Test
end ErdosWoods.Three.Charts
