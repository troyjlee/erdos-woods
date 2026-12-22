import SelectedCascadeWide
import SelectedCascadeProgrammed
import SelectedCascadeOutlet
/-! Scoring a polynomial table and two streams of source letters on the cold grid. -/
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


def board (P : Mux K A J D N) (Δ : Finset D) : Board Δ where
  base i := P.base i
  time i := P.start i
  label i := P.sector i

abbrev Scalars (L : ScaledModel v κ) := L.I → L.B

def constant (R : S.Run T L) : Scalars L →+* Batch R where
  toFun x m _ := x m
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl

omit [Fintype J] [Fintype D] in
theorem const_mul (q) (x : Batch R) : constant R q * x = amplify L q x := rfl

namespace Plot
variable (C : Plot S T Δ)

def amount (j : Point Δ N) :=
  if j.2 = 0 then C.tax j.1 else (C.lead j.1).f.edge j.2

omit [Fintype J] in
theorem amount_dst (e : Hop Δ N) :
    C.amount (dst e) = (C.lead e.1).f.edge e.2.succ := by
  simp [amount,dst]

omit [Fintype J] in
theorem amount_root (d : Δ) : C.amount (root d) = C.tax d := by
  simp [amount,root]

structure Base (R : S.Run T L) (Δ : Finset D) (x : Point Δ N → Batch R) : Prop where
  local' : ∀ e, Local R e.1 e.2 (x (src e))
  clean : ∀ e, Clean L R.env (P.sector e.1) (x (src e))

def letters (R : S.Run T L) (Δ : Finset D) (j : Point Δ N) :=
  Tape.input R j.1 j.2

theorem source_base : Base R Δ (letters R Δ) :=
  ⟨fun _ => Tape.source R _ _,fun _ => clean_input R _ _⟩

structure Units (L : ScaledModel v κ) (k : Kit Δ N (Scalars L)) : Prop where
  up : ∀ i j, Tiny L (k.up i j) 0
  low : ∀ i j, Tiny L (k.low i j) 0
  fore : ∀ i j, Tiny L (k.fore i j) 0
  back : ∀ i j, Tiny L (k.back i j) 0
  turn : ∀ i j, Tiny L (k.turn i j) 0
  first : ∀ d e, Tiny L (k.first d e) 0
  scale : ∀ l, Tiny L (k.scale l) 0
  front : ∀ d, Tiny L (k.front d) 0
  echo : ∀ t i j, Tiny L (k.echo t i j) 0
  all : ∀ i j, Tiny L (k.all i j) 0

structure Installed (C : Plot S T Δ) (R : S.Run T L) where
  kit : Kit Δ N (Scalars L)
  W : Point Δ N → Scalars L
  δ : Scalars L
  y : Point Δ N → Batch R
  sparse : kit.Sparse (board P Δ)
  unit : Units L kit
  wide : C.Wide
  bill : ∀ e : Hop Δ N, Tiny L (W (dst e)) (C.amount (dst e))
  rootFee : ∀ d, Tiny L (W (root d) / R.gauge d) ((C.lead d).f.edge 0)
  cost : Tiny L δ (-C.W)
  label : Base R Δ y

end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
