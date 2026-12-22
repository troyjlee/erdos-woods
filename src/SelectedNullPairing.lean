import SelectedNullColored
import SelectedNullPanel
import SelectedNullPrimes

/-!
# Paired frequency profiles on the physical layout

Finite copies give the actual nonnegative orders. The two projections are
real-valued; all transport statements permit the negative antisymmetric mode.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

def Book.colors (B : Book Y) (F : Layout s) (q : B.Label → ℕ) (b : Bool) (I : F.Piece) :=
  ∑ l, q l * (B.tile l).bitAt b I.val.lo

def Book.modes (B : Book Y) (D : ℕ) (q : B.Label → ℝ) (k : Mode) :=
  project (B.recipe q) D k

theorem Book.modes_low (B : Book Y) (q : B.Label → ℝ) (k : Mode) {n : ℕ} (hn : n < D) :
    B.modes D q k n = 0 := by
  have h : (n:ℝ)/D < 1 :=
    (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt hn : (0:ℝ) < D)).mpr (by exact_mod_cast hn)
  simp [modes,project,recipe,fun l b => (B.tile l).below b (by positivity) h]

structure Paired (F : Layout s) (w : Bool → F.Piece → ℕ) (D H N : ℕ) (f : Mode → ℕ → ℝ) : Prop where
  outer : Outer F D H N
  low : ∀ k n, n < D → f k n = 0
  represents : ∀ k, Represents D (D*H*N) (f k) univ
    (fun I : F.Piece => I.val.lo) (fun I => I.val.hi) (stripe F w k)

theorem Plan.paired (p : Plan B D H) (o : Outer F D H N) (q : B.Label → ℕ) :
    Paired F (B.colors F q) D H N (B.modes D fun l => q l) := by
  refine ⟨o,fun k _ hn => B.modes_low _ k hn,fun k => ?_⟩
  have he : stripe F (B.colors F q) k =
      fun I : F.Piece => (B.recipe (fun l => q l) true I.val.lo +
        k.sign * B.recipe (fun l => q l) false I.val.lo)/2 := by
    ext I
    rw [B.recipe_cast q true I.val.pos.le,B.recipe_cast q false I.val.pos.le]
    rfl
  rw [he]
  exact p.recipe_profile o _ _

namespace Paired
variable {w : Bool → F.Piece → ℕ} {f : Mode → ℕ → ℝ} (h : Paired F w D H N f)
include h

theorem large : H*N < 2^F.last := by
  have h₁ : F.domain.hi ≤ (2:ℝ)^F.last := F.has_bound.choose_spec
  rw [h.outer.finish] at h₁
  exact_mod_cast h₁

theorem hits (k : Mode) (z : ℝ) : F.step (stripe F w k) z = grid D (D*H*N) (f k) z := by
  simpa only [Layout.step,Band.mem_iff,Set.mem_Ico] using (h.represents k).hits z

theorem mass_eq (k : Mode) :
    F.average (stripe F w k) = D * mass (D*H*N) (f k) :=
  (h.represents k).mass

theorem length_eq (k : Mode) :
    F.logarithmic (stripe F w k) = length (D*H*N) (f k) := by
  unfold Layout.logarithmic
  simp_rw [Band.len_eq]
  exact (h.represents k).length

end Paired
#print axioms Plan.paired
end ErdosWoods.Comparison.Orders.Null
