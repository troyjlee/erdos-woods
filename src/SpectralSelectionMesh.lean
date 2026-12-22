import SpectralLayout
import SelectedEstimate
import OrdersSweepSpots

/-!
# Use the divided spectral interval itself as the selection mesh
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open Finset NumberField Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral Tree.Tiling
open scoped Classical
variable {s : Size} (F : Layout s)

theorem log_height : F.domain.len = log F.domain.hi := by
  rw [Band.len_eq,F.start,log_one,sub_zero]

def mesh : Mesh F.Piece where
  band I := I.val
  high := log F.domain.hi
  pos := by rw [← log_height];exact F.domain.len_pos
  length := by
    rw [←log_height,←F.cells.lengths]
    exact Finset.sum_attach _ _
  fills x hx := by
    have he₀ : F.domain.lo ≤ exp x := F.start.le.trans (one_le_exp hx.1)
    have he₁ : exp x < F.domain.hi := (lt_log_iff_exp_lt F.domain.hi_pos).mp hx.2
    obtain ⟨I,hI,hx⟩ := F.cells.cover (exp x) ⟨he₀,he₁⟩
    exact ⟨⟨I,hI⟩,(log_le_iff_le_exp I.pos).mpr hx.1,(lt_log_iff_exp_lt I.hi_pos).mpr hx.2⟩

theorem mesh_bounds : Palette.InBounds F.mesh := by
  intro i
  obtain ⟨h₁,h₂⟩ := Band.le_iff.mp (F.cells.under _ i.property)
  exact ⟨F.start.ge.trans h₁,log_le_log i.val.hi_pos h₂⟩

theorem mesh_apart (a b : F.Piece) (x : ℝ) (ha : x ∈ F.mesh.band a)
    (hb : x ∈ F.mesh.band b) : a = b := by
  by_contra hn
  exact Set.disjoint_left.mp
    (F.cells.apart _ a.property _ b.property (fun he => hn (Subtype.ext he))) ha hb

#print axioms mesh_bounds
#print axioms mesh_apart

end ErdosWoods.Comparison.Orders.Discount.Layout
