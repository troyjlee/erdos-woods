import SelectedNullOriginal

/-!
# Vanishing charge of the common translation

Only the full alphabet is needed here. Its degree-independent baseline
is multiplied by the chosen constant C and added to the fixed,
truncated order on the core, with no new carry on the exterior.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount ErdosWoods.Comparison.Four.Spectral
variable {Y : Type} [Fintype Y] {B : Book Y} {D R L H : ℕ}

namespace Book

def background (B : Book Y) (D C : ℕ) (n : ℕ) : ℝ := C * (B.principal (n/D):ℝ)

def scalar (B : Book Y) (D R L C : ℕ) := B.background D C + original D R L

theorem background_eq (B : Book Y) (D C : ℕ) :
    B.background D C = (C:ℝ) •
      project (B.recipe (fun l => ↑(B.copies 1 0 l))) D .principal := by
  ext n
  simp only [Pi.smul_apply,smul_eq_mul,project,Mode.sign,background]
  rw [B.recipe_cast _ true (by positivity),B.recipe_cast _ false (by positivity),
    B.baseline true (by positivity),B.baseline false (by positivity)]
  ring

theorem principal_low (B : Book Y) {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    B.principal x = 0 := by
  rw [← B.baseline true hx]
  exact sum_eq_zero fun l _ => by simp [Tile.bitAt,(B.tile l).below true hx h]

theorem scalar_low (B : Book Y) (R L C : ℕ) {n : ℕ} (hn : n < D) :
    B.scalar D R L C n = 0 := by
  have h : (n:ℝ)/D < 1 := (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt hn)).mpr
    (by exact_mod_cast hn)
  simp [scalar,background,B.principal_low (by positivity) h,original_low hn]

end Book

namespace Plan

variable (p : Plan B D H)
include p

theorem principal_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (e : ⌊D*x⌋₊ = ⌊D*y⌋₊) :
    B.principal x = B.principal y := by
  rw [← B.baseline true hx,← B.baseline true hy]
  exact sum_congr rfl fun l _ => by rw [p.cell l true hx hy e]

theorem principal_blank (N : ℕ) {x : ℝ} (hx : ↑(H*N:ℕ) ≤ x) (hx' : x < ↑(H*N:ℕ)+1) :
    B.principal x = 0 := by
  rw [← B.baseline true ((Nat.cast_nonneg _).trans hx)]
  exact sum_eq_zero fun l _ => by simp [Tile.bitAt,p.blank l N true hx hx']

theorem principal_at {x : ℝ} (hx : 0 ≤ x) :
    B.principal (⌊(D:ℝ)*x⌋₊/D) = B.principal x := by
  have hd := p.resolution
  exact p.principal_cell (by positivity) hx (by rw [mul_div_cancel₀ _
    (by positivity : (D:ℝ) ≠ 0),Nat.floor_natCast])

theorem cancels_background (C : ℕ) : Cancels .principal (B.background D C) (D*H) := by
  rw [B.background_eq]
  exact (p.recipe _ _).smul _

theorem scalar_limit {s : Size} {A : Layout s} {t : A.Piece → ℕ} (h : A.Carries t R L)
    (hH : R*L ≤ H) (C : ℕ) :
    Tendsto (fun N => D * Null.energy .principal (D*H*N) (B.scalar D R L C))
      atTop (𝓝 (Trace.energy R L)) := by
  have he := pair_limit (original_low p.resolution) (fun _ => original_high p.resolution)
    (by rw [mul_assoc];exact Nat.mul_le_mul_left D hH) (p.cancels_background C)
  rw [← h.energy_regrid p.resolution]
  exact he.const_mul _

theorem scalar_small {s : Size} {A : Layout s} {t : A.Piece → ℕ} (h : A.Carries t R L)
    (hH : R*L ≤ H) (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : Layout s) (u : F.Piece → ℕ),
      F.Follows u D H N (B.scalar D R L C) →
      ∀ S, Trace.Covers S H N → |F.gridCharge u D H N (B.scalar D R L C) S -
        Trace.energy R L| < ε := by
  filter_upwards [(Metric.tendsto_nhds.mp (p.scalar_limit h hH C) ε he)] with N hN
  intro F u hu S hS
  rwa [hu.charge_eq hS,← Real.dist_eq]

end Plan
end ErdosWoods.Comparison.Orders.Null
