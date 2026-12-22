import SpectralRestriction

/-!
# Supply and absorption supported on a single component

The same charged construction works for either extreme value on
the complementary components. This permits both kinds of exchanges
on one common symmetric space. The comparison cost is independent
of K, even when departing profiles carry a nonzero baseline.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}

theorem Available.relax (h : Available P c A B n u) (hn : n ≤ k) (hu : u ≤ v) :
    Available P c A B k v := by
  obtain ⟨F,hF⟩ := h.mono hn
  exact ⟨F, { hF with arch := hF.arch.trans (by gcongr) }⟩

namespace Extension.Request

theorem overhead_nonneg : 0 ≤ overhead c P := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg _)
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

variable (E) (R : P.Request) {S : Set X} (hs : ClosedUnder c S) (he : R.Edges c)
include hs he

theorem send_clipped (up : Bool) :
    Sends P c E (R.clipped S up) (8*K+6) (6*overhead c P) := by
  have initial := Available.send E _ (R.trim_edges S hs he)
  have aux (T : Set X) := Available.packet E c (P:=P) (a:=mask P T) (mask_ok T)
  have hp := overhead_nonneg (c:=c) (P:=P)
  cases up
  · obtain ⟨h,l,r⟩ := R.mask_low S
    have hg := Available.receive E _ (R.high_edges S hs)
    rw [← r] at hg
    have hh := initial.serial (Available.combine false hs h (aux S) hg)
    rw [← l]
    exact hh.relax (by omega) (by linarith)
  · obtain ⟨h,l,r⟩ := R.mask_high S
    have hg := Available.receive E _ (R.low_edges S hs)
    rw [← l] at hg
    have hh := initial.serial (Available.combine true hs.compl h (aux Sᶜ) hg)
    rw [← r]
    exact hh.relax (by omega) (by linarith)

theorem receive_clipped (up : Bool) :
    Receives P c E (R.clipped S up) (8*K+6) (6*overhead c P) := by
  have last := Available.receive E _ (R.trim_edges S hs he)
  have hp := overhead_nonneg (c:=c) (P:=P)
  cases up
  · obtain ⟨h,l,r⟩ := R.unmask_low S
    have hg := Available.zero E c (P:=P) (a:=strip P) strip_ok
    rw [← l] at hg
    rw [← r] at last
    have hf := Available.send E _ (R.low_edges S hs)
    exact ((Available.combine true hs.compl h hf hg).serial last).relax (by omega) (by linarith)
  · obtain ⟨h,l,r⟩ := R.unmask_high S
    have hg := Available.receive E (allHigh P) (all_edges (c:=c))
    rw [← r] at hg
    rw [← l] at last
    have hf := Available.send E _ (R.high_edges S hs)
    exact ((Available.combine false hs h hf hg).serial last).relax (by omega) (by linarith)

#print axioms send_clipped
#print axioms receive_clipped
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
