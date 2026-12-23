import Three.Charts.Factor

/-! # A two-scale rule comparison with loss 13 W ε / N -/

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


private theorem normalize {d g n γ x y M u v z : ℝ} (hn : 0 < n)
    (h : (d*(g*n) - γ*n)*x ≤ M-u-v+z)
    (hs : -u-v+z ≤ 3*w*z) (hb : M ≤ d*(g*n)*y + 10*w*z) :
    (d*g-γ)*x ≤ d*g*y + 13*w*z/n := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hn]
  linear_combination h + hb + hs

private theorem slopes {x y : w689164 (Atom T)} {v : T.V}
    (he : 0 ≤ ε) (h : x.v783589 (Regular T k (some v)))
    (g : y.v783589 (Regular T k none)) (hw : w756867 x + w756867 y ≤ w) :
    -L.Ψ (some v) (x.eval L.val) - L.Ψ none (y.eval L.val) + ε ≤ 3*w*ε := by
  have hx : -((3*(w756867 x:ℝ)-2)*ε) ≤ L.Ψ (some v) (x.eval L.val) :=
    (w614095 L).w108687 (some v) x h ((Nat.le_add_right _ _).trans hw)
  have hy : -((3*(w756867 y:ℝ)-2)*ε) ≤ L.Ψ none (y.eval L.val) :=
    (w614095 L).w108687 none y g ((Nat.le_add_left _ _).trans hw)
  have q : (w756867 x:ℝ)+w756867 y ≤ w := by exact_mod_cast hw
  linarith only [hx,hy,mul_le_mul_of_nonneg_right q he,he]

theorem relative (h : Bounded T s.base k) (hd : s.δ ≤ 1)
    (ho : OriginBound T a₀) (he : 0 ≤ ε) :
    (dp a.r.z a.f.ϖ*a.f.g - a.r.γ) *
      w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.target) ≤
    dp a.r.z a.f.ϖ*a.f.g *
      (w919496.rel (value s L.val true (a.src a₀)) (value s L.val false a.f.P) +
       w919496.rel (value s L.val true (a.src a₀)) (value s L.val true a.flag)) +
      13*w*ε/s.base.N := by
  have hx := a.src_ok h hd ho
  have hy := a.target_ok h hd
  have sum := (a.pairs s a₀ h.wf).1
  have liouville := L.w060706 _ a.mem (expand T s true (a.src a₀))
    (expand T s false a.target)
    (hx.mono fun _ v => v.1) (hy.mono fun _ v => v.1)
    (hx.mono fun _ v => v.2) (hy.mono fun _ v => v.2) sum
    (fun β => (le_box L.val s true (a.src a₀)).trans
      (w403962.w300987.w005712 T s.base L.val β)) (a.cap L.val s a₀)
  simp only [a.factor,List.map_singleton,List.sum_singleton] at liouville
  exact normalize s.base.w161285 liouville (slopes L he hx hy sum)
    (a.charged L h hd he (value s L.val true (a.src a₀)))

#print axioms relative
end Test
end ErdosWoods.Three.Charts
