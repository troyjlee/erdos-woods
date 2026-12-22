import SpectralPrepared
import SpectralMarkers

/-!
# A common packet presentation of the two marked columns
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

open ErdosWoods.Comparison.Orders.Symmetric (arch rowBound J rank)
variable {c : Board E F → Board E F → ℝ} {p : ℕ}

def charge (c : Board E F → Board E F → ℝ) (n p : ℕ) :=
  Design.initialCost (V.schedule r F) c + (V.schedule r F).bill c n p +
  Design.error (Class E s) n c (V.extension r F)

def budget (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ) :=
  Design.ceiling (Class E s) n K (rowBound (2*m)) * 2

structure Presentation (V : Settings A t m K d Z C) (r : Radicals q.value E) (F : Layout s)
    (c : Board E F → Board E F → ℝ) (n p : ℕ) where
  rounds : m = n*p
  support : r.Relevant F c
  plan : Recipe (blank E (Board E F)) ((V.schedule r F).stage (r.actual s (2*m)).frames m m)
  cost : Prepared (V.extension r F) c (arch E) plan (Design.rawCount (Class E s) n K)
    (Design.ceiling (Class E s) n K (rowBound (2*m))) (V.charge r F c n p)

theorem present (hm : m = n*p) (hc : r.Relevant F c) :
    Nonempty (V.Presentation r F c n p) := by
  let B := r.actual s (2*m)
  obtain ⟨R,hR⟩ := (V.design r F).build hm (V.compatible r F hc) (V.supported r F hc)
    B.bound B.det (V.common r F)
  obtain ⟨G,hG⟩ := hR.prepare
  exact ⟨hm,hc,G,hG⟩

namespace Presentation
variable {V r F} (P : V.Presentation r F c n p)

def matrix := ((r.actual s (2*m)).mapToBlocks (V.schedule r F) P.plan).L

def vector :=
  Index.orders P.plan.process.grade ((V.schedule r F).list m m) P.plan.output

def patterns :=
  Index.pair P.plan.process.grade ((r.actual s (2*m)).marker (V.schedule r F))

def lifts (x : Board E F) :
    Lift P.matrix (P.plan.input x) (P.vector x) (P.patterns x) 1 :=
  (r.actual s (2*m)).fields (V.schedule r F) P.plan x

theorem main_order (x : Board E F) (i : Rows (2*m)) :
    P.vector x ⟨Index.main P.plan.process.grade,i⟩ =
    F.offset (V.trace F) (2*m) (r.cellLabel F x.1 x.2) +
      i.val * F.main (r.cellLabel F x.1 x.2) :=
  V.final_eq r F x i

theorem main_pair (x : Board E F) :
    P.patterns x (Index.main P.plan.process.grade) =
      (algebraMap (𝓞 E) E).mapMatrix
        (Relative.constants (r.sheetRows F (r.cellLabel F x.1 x.2)) x.1) :=
  V.marker_eq r F x

theorem count : Fintype.card P.plan.In ≤ Design.count (Class E s) n K * (2*m+1) :=
  P.cost.input_count.trans (by simp [Rows,Design.count])

theorem control (σ : E →+* ℂ) :
    Controls (InfinitePlace.mk σ).val P.plan.process.supply.L (budget E s n K m) :=
  P.plan.process.supply_bound (P.cost.bound _ ⟨σ,rfl⟩)

#print axioms lifts
end Presentation

#print axioms present
end Settings
end ErdosWoods.Comparison.Orders.Radicals
