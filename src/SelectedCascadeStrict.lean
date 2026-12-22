import SelectedCascadeCompact
import SelectedCascadePotential
/-! Uniformly compensate for the polynomial approximation at all testing vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

open Filter Topology MvPolynomial Hermite

theorem line_cont : Continuous g.line := by
  apply continuous_matrix
  intro i j
  cases i using tip_cases with
  | ht d => simp [line]; exact continuous_const
  | hs e =>
    simp only [line,move_src]
    by_cases he : dst e = j <;> simp [he,leg] <;> fun_prop

def price (v x : Point D N → ℂ) :=
  (g.A.gate.potential (g.line v) (g.A.enter x)).re

theorem prices {r : ℝ} {m : D → ℝ} {v x : Point D N → ℂ}
    {w y : ℕ → Point D N → ℂ} (hv : g.Rim r m v)
    (hw : Tendsto w atTop (𝓝 v)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => g.price (w n) (y n)) atTop (𝓝 (g.price v x)) := by
  have hf : Tendsto (fun i => g.A.enter (y i)) atTop (𝓝 (g.A.enter x)) :=
    lim_move tendsto_const_nhds hy
  exact Complex.continuous_re.continuousAt.tendsto.comp (g.A.gate.potential_limit hv.damping
    ((g.line_cont.tendsto _).comp hw) hf)

variable {R : Type} [CommRing R] {c : R →+* ℂ} {g : Sheet B N} {r : ℝ} {m : D → ℝ}
  {q : ℕ → Kit D N (MvPolynomial (Point D N) R)}

abbrev resolve (c : R →+* ℂ) (p : Kit D N (MvPolynomial (Point D N) R))
    (v : Point D N → ℂ) := p.map (eval₂Hom c v)

def Admitted (g : Sheet B N) (m : D → ℝ) (ε : ℝ)
    (p : Kit D N (MvPolynomial (Point D N) R)) (c : R →+* ℂ)
    (v x : Point D N → ℂ) (d : ℂ) :=
  let k := resolve c p v
  ∀ u, test (center m (k.output B v (1-d) x (star x))) (weight m (k.hessian v (1-d))) u ≤
    g.price v x + ε

theorem Converges.strict (h : g.Converges c (g.Rim r m) q)
    (hr : 0 < r) (hh : r < 1) (hm : ∀ d, 0 < m d) {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ v, g.Rim r m v → ∀ x, (∀ i, ‖x i‖ ≤ M) →
      ∀ d : ℂ, ‖d‖ ≤ exp (-(n:ℝ)) → g.Admitted m ε (q n) c v x d := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.prod {v | g.Rim r m v}
        {x : Point D N → ℂ | ∀ i, ‖x i‖ ≤ M},
      ∀ d : ℂ, ‖d‖ ≤ exp (-(n:ℝ)) → g.Admitted m ε (q n) c u.1 u.2 d from
    this.mono fun n hn v hv x hx => hn (v,x) ⟨hv,hx⟩
  apply uniform_shrink ((g.rim_compact hr hh hm).prod (box_compact M))
  intro n u δ p hp hn hu hd
  have hv : g.Rim r m p.1 := hp.1
  have hk := h.limit hv hn hu.fst_nhds
  have hd' : Tendsto (fun i => 1-δ i) atTop (𝓝 1) := by
    simpa only [sub_zero] using hd.const_sub 1
  have ht := hk.output hu.fst_nhds hd' hu.snd_nhds hu.snd_nhds.star B
  have hz := hk.hessian hu.fst_nhds hd'
  have hc : Continuous (center m) := by unfold center; fun_prop
  have hm' : Continuous (weight m) := by
    apply continuous_matrix
    intro i j
    simp only [weight,of_apply]
    fun_prop
  apply uniform_test ((hc.tendsto _).comp ht) ((hm'.tendsto _).comp hz)
    (g.prices hv hu.fst_nhds hu.snd_nhds) he (show 0 < (1-r^2)/2 by nlinarith)
  intro u
  rw [g.read r m p.1 hv,g.quad]
  exact g.A.gate.major hv.damping hv.socket u _

#print axioms Converges.strict
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
