import SelectedCascadeMatcher
import SelectedCascadeIntegers
/-! The integral approximation of every table coefficient survives the transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


open MvPolynomial
variable (L : ScaledModel v κ)

def coeff : localRing v →+* Scalars L :=
  (Pi.constRingHom L.I L.B).comp (put v L.B)

theorem tiny_coeff (q : localRing v) : Tiny L (coeff L q) 0 := by
  intro m
  have h : L.emb (put v K q) = put v L.B q :=
    DFunLike.congr_fun (put_comp v L.emb) q
  change (L.lab m).av (put v L.B q) ≤ _
  rw [← h, L.av_emb, zero_div, neg_zero, exp_zero]
  exact rpow_le_one (v.abv.nonneg _) q.property (L.t_pos m).le

variable {L}

theorem tiny_eval {ι : Type} {x : ι → Scalars L}
    (hx : ∀ i, Tiny L (x i) 0) (f : MvPolynomial ι (localRing v)) :
    Tiny L (eval₂Hom (coeff L) x f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [eval₂Hom_C]; exact tiny_coeff L q
  | add _ _ h g => rw [map_add]; exact h.add g
  | mul_X _ i h =>
    rw [map_mul,eval₂Hom_X']
    exact (h.mul (hx i)).mono (add_zero (0:ℝ)).ge

omit [Fintype D] in
theorem units {x : Point Δ N → Scalars L} (hx : ∀ i, Tiny L (x i) 0)
    (Q : Kit Δ N (MvPolynomial (Point Δ N) (localRing v))) :
    Plot.Units L (Q.map (eval₂Hom (coeff L) x)) := by
  constructor <;> intros <;> exact tiny_eval hx _

#print axioms units
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
