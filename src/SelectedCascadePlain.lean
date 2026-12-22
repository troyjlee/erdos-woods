import SelectedCascadeBank
/-! Evaluation of the simultaneous polynomial on the undeformed face. -/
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
def armed (Δ : Finset D) (i : D) : Bool := decide (i ∈ Δ)

structure Full (P : Mux K A J D N) (Δ : Finset D) : Prop where
  one (d : Δ) : (P.win d).d = 1
  free (d : Δ) : (P.win d).cut.J = (P.win d).cut.I

namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)


open Beam.Links
variable [Fintype J] [Fintype D]

def original (Δ : Finset D) (d : D) (x : P.Assign n) :=
  (build P (armed Δ) e 0 n).signal f (forward (armed Δ) (z ∘ some)) d x

omit [NumberField K] in
private theorem expand (d : D) (x : P.Assign n) :
    original e f z Δ d x =
      ∑ t, forward (armed Δ) (z ∘ some) d (pick P (armed Δ) d t) *
        f (P.coefficient e true n d t x) := by
  simp only [original,build,Beam.Fold.rig,Rig.signal,map_sum,mul_sum,sum_filter]
  rw [sum_comm]
  simp [apply_ite f,mul_ite,Mux.rig]

omit [NumberField K] in
theorem inactive {d : D} (hd : d ∉ Δ) (x : P.Assign n) :
    idle e f z d x = original e f z Δ d x := by
  simp [expand,idle,pick,armed,hd,forward]

omit [Fintype J] [Fintype D] [NumberField K] in
private theorem sole (h : Full P Δ) (d : Δ) (a : P.Piece d) : a = P.core d := by
  apply Subtype.ext
  have h₁ := (P.win d).cut.parts_self (h.free d)
  have ha := (congrArg (fun s : Finset Sector => a.val ∈ s) h₁).mp a.property
  exact (mem_singleton.mp ha).trans (h.free d).symm

theorem active (h : Full P Δ) (hz : z none = 1) (d : Δ) (x : P.Assign n) :
    A₀.input e u f z x d = original e f z Δ d x := by
  rw [input,matrix,hz,sub_self,Kit.original _ _ _ _ (A₀.sparse.map _).ordered,expand]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_option, Fintype.sum_eq_single (P.core d)]
  · simp [forward,pick,armed,d.property,Mux.coefficient,h.one d,tap,srcs,mul_add,
      pins,edgeVar,sig]
  · exact fun a ha => (ha (sole h d a)).elim

#print axioms active
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
