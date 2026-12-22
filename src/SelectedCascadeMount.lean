import SelectedCascadeDescry
/-! The polynomial kit gives exactly its commanded cold readings. -/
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

variable {P e} {v : FinPlace K} {n : ℕ} {B : P.Schedule v 0}
  {T c : ℝ} [Fintype D]
open Beam.Links

variable [Fintype J] {S : Gauss.System e} (Z : Zoom S)
  (H : Door B Δ T c)
namespace Door


open MvPolynomial
variable (A₀ : Bank P Δ v) (u : Gal(K/ℚ))

def mount : H.C.Installed (chart Z H).run where
  kit := A₀.kit.map (eval₂Hom (coeff (Z.coldLab v)) (W Z B Δ T c))
  W := W Z B Δ T c
  δ := turn Z B Δ T c
  y := (chart Z H).reflection u
  sparse := A₀.sparse.map _
  unit := units (integral Z H) _
  wide := H.wide
  bill := bill Z H
  rootFee := coverRoot Z H
  cost := (charged Z H).mono (by linarith)
  label := (chart Z H).reflected _ _

open Tape

def view (m : Z.I) (x : P.Assign (Z.b m)) :
    Batch (chart Z H).run →+* S.B :=
  (Pi.evalRingHom (fun _ : P.Assign (Z.b m) => S.B) x).comp (Pi.evalRingHom _ m)

theorem map_at (m : Z.I) (x : P.Assign (Z.b m)) :
    (mount Z H A₀ u).table.map (view Z H m x) =
      A₀.matrix S.arena.emb (S.arena.x (first B Δ T c (Z.b m))) := by
  let g := ((view Z H m x).comp (constant (chart Z H).run)).comp
    (eval₂Hom (coeff (Z.coldLab v)) (W Z B Δ T c))
  change A₀.kit.map g = A₀.kit.map _
  congr 1
  ext j
  · simp only [g,RingHom.comp_apply,eval₂Hom_C]
    exact (DFunLike.congr_fun (put_comp v S.arena.emb) j).symm

  · simp only [g,RingHom.comp_apply,eval₂Hom_X']
    rfl

theorem reflect (m : Z.I) (x : P.Assign (Z.b m)) (d : Δ) :
    let I := mount Z H A₀ u
    I.table.output (board P Δ) I.vars I.turn (Plot.letters (chart Z H).run Δ) I.y d m x =
      A₀.input e u S.arena.emb (S.arena.x (first B Δ T c (Z.b m))) x d := by
  intro I
  let G := view Z H m x
  have hl : G ∘ Plot.letters (chart Z H).run Δ = Bank.srcs e S.arena.emb Δ x :=
    funext fun j => ((chart Z H).literal j.1 j.2 m x).symm
  refine (I.table.map_output G (board P Δ) I.vars I.turn _ I.y d).trans ?_
  rw [hl,show I.table.map G = _ from map_at Z H A₀ u m x]
  rfl

#print axioms reflect
end Door
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
