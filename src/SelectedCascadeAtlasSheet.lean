import SelectedCascadeAtlas
/-! Installation of an atlas, closing each channel with a scalar terminal gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Jacobi Jacobi.Trail Sensor Profile
namespace Carriers

variable {K X D J : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {Δ : Finset D}
  {I : Type} {Y : I → Type}

namespace Atlas
open Ledger
variable [Fintype I] [∀ i, Fintype (Y i)] (a : Atlas P Δ Y)


def support (i : I) (y : Y i) : Band := (board P Δ).freq (src (a.key ⟨i,y⟩))

abbrev Data := ∀ i : I, Gauge (a.support i)

def lastMass (P : Mux K A J D N) (d : D) := massAt P d (Fin.last N)

omit [Fintype I] [∀ i, Fintype (Y i)] in
theorem lastMass_pos (P : Mux K A J D N) (d : D) : 0 < lastMass P d :=
  mul_pos (P.weight_pos d) (pow_pos (ratio_pos _) _)

variable (G : a.Data) (h : Separated P Δ)

def full : ∀ i, Gauge (fun x => (board P Δ).freq (a.location ⟨i,x⟩))
  | .inl i => G i
  | .inr d => Gauge.terminal (lastMass_pos P d) (fun _ => (board P Δ).freq (tip d))

def gate (h : Separated P Δ) : Sheet (board P Δ) N where
  toGauge := Gauge.patch a.location (a.full G)
  timed := Gauge.patch_graded _ _ (a.same a.timed)
  based := Gauge.patch_graded _ _ (a.same a.based)
  closed := Gauge.patch_graded _ _ (a.same (by
    intro i x y; simp [Board.tail,src]))
  gap i j := h i.1 j.1 i.2 j.2

theorem left (i : I) (x : Y i) :
    (a.gate G h).L (src (a.key ⟨i,x⟩)) (src (a.key ⟨i,x⟩)) = (G i).L x x :=
  Gauge.spread_here a.location (fun j => (a.full G j).L) (.inl i) x x

theorem right (i : I) (x : Y i) :
    (a.gate G h).U (src (a.key ⟨i,x⟩)) (src (a.key ⟨i,x⟩)) = (G i).U x x :=
  Gauge.spread_here a.location (fun j => (a.full G j).U) (.inl i) x x

theorem last (d : Δ) :
    (a.gate G h).L (tip d) (tip d) = √(lastMass P d) := by
  refine (Gauge.spread_here a.location (fun j => (a.full G j).L) (.inr d) () ()).trans ?_
  simp [full,Gauge.terminal]

#print axioms gate
end Atlas
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
