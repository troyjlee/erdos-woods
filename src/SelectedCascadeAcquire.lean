import SelectedCascadeSecurity
/-! Transfer to the joint observation algebra at the first prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)


open OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Finite X] [Fintype J] [Fintype D] [Algebra.IsAlgebraic ℚ F] {e}
  (S : Gauss.System e) {w : Port P n → ℝ}

theorem pulse_small (hw : Allows w) (d : D) (x : P.Assign n) :
    S.cold.av ((A₀.pulse e u n).read S.arena w d x) ≤ 1 := by
  by_cases hd : d ∈ Δ
  · rw [A₀.read e u _ w ⟨d,hd⟩ x]
    exact S.cold.int.mul_mem (natCast_mem _ _) ((secure S hw).safe A₀ e u x _)
  rw [omit_read _ _ _ _ _ _ hd]
  exact (secure S hw).still e x d

theorem offered (hw : Allows w) (h : ℕ) (k : Powers P n) :
    (fun x => A₀.joint e u S.arena.emb (S.arena.x w) h x k) ∈
      Site.ring S.cold.lab ((A₀.pulse e u n).read S.arena w) := by
  let r := ((A₀.pulse e u n).read S.arena w)
  let U := Site.ring S.cold.lab r
  have hr (d) : r d ∈ U := Site.coord _ _ (A₀.pulse_small u S hw d)
  have hc (a) : (fun _ => S.arena.emb a) ∈ U :=
    Site.fixed _ _ ((secure S hw).fixed a)
  have ht (d j) : (fun _ => A₀.twist S.arena.emb (S.arena.x w) d j) ∈ U :=
    Site.fixed _ _ ((secure S hw).curvature A₀ d j)

  refine closed A₀ e u S.arena.emb (S.arena.x w) (U:=U)
    (fun d j => Site.fixed _ _ ((secure S hw).marks d j)) hc ?_ ht ?_ h k
  · intro d
    have h₁ : 0 < A₀.factor e u n := factor_pos A₀ e u n
    have h₂ : (A₀.factor e u n : S.B) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
    have hy : (fun _ => S.arena.emb ((A₀.factor e u n:F)⁻¹)) * r d =
        fun x => A₀.input e u S.arena.emb (S.arena.x w) x d := by
      funext x
      rw [Pi.mul_apply,map_inv₀,map_natCast,show r d x = _ from A₀.read e u _ w d x]
      exact inv_mul_cancel_left₀ h₂ _
    rw [←hy]
    exact U.mul_mem (hc _) (hr d)
  · intro d hd
    rw [←funext (A₀.omit_read e u _ w d hd)]
    exact hr d

#print axioms offered
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
