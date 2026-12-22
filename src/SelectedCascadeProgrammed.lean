import SelectedCascadeTorusMean
/-! One polynomial realization at every sufficiently large switch and phase order. -/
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

open Filter Topology MvPolynomial

theorem nonnegative {r : ℝ} {m : D → ℝ} {v : Point D N → ℂ} (h : g.Rim r m v) (x) :
    0 ≤ g.price v x := by
  simpa only [test,price,size_zero,zero_dotProduct,Complex.zero_re,zero_mul,
    sub_zero,mul_zero,add_zero] using
      (g.A.gate.major h.damping h.socket 0 (g.A.enter x))

variable {R : Type} [CommRing R]

/-- All the observations synthesized from a single correction table. -/
structure Programmed (g : Sheet B N) (c : R →+* ℂ) (r : ℝ) (m : D → ℝ)
    (ε M : ℝ) (n q : ℕ) where
  kit : Kit D N (MvPolynomial (Point D N) R)
  sparse : kit.Sparse B
  test : ∀ v, g.Rim r m v → ∀ x, (∀ i, ‖x i‖ ≤ M) →
    ∀ d : ℂ, ‖d‖ ≤ exp (-(n:ℝ)) → g.Admitted m ε kit c v x d
  mean : ∀ z : ℂ, IsPrimitiveRoot z q → ∀ v, g.Rim r m v →
      ∀ x, (∀ i, ‖x i‖ ≤ M) →
        (𝔼 j : Fin q, g.price (z^j.val • v) x) ≤ g.toGauge.value x + ε

theorem program {c : R →+* ℂ} (hc : Approx.Dense c) {r ε : ℝ} {m : D → ℝ}
    (hr : 0 < r) (hh : r < 1) (hm : ∀ d, 0 < m d) (he : 0 < ε) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ᶠ q in atTop, Nonempty (g.Programmed c r m ε M n q) := by
  have hn : ∃ v, g.Rim r m v := by
    refine ⟨fun i => (g.radius r m i : ℂ),hr,hh,hm,fun i => ?_⟩
    exact (Complex.norm_real _).trans (abs_of_pos (g.radius_pos r m hr hm _))
  obtain ⟨p,hp,hs⟩ := g.tables hc hn (fun _ h => h.damping)
  filter_upwards [hp.strict hr hh hm he M] with n ht
  filter_upwards [g.mean_bound hr hh hm he M] with q hu
  exact ⟨p n, hs n, ht, hu⟩

#print axioms program
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
