import SelectedNullCommon
import SelectedNullLimits

/-!
# Fixed rational core and enlarged scalar order

First choose the core to make the original trace charge small. Then
choose the signed alphabet and its mesh. Each prescribed baseline
multiplier works for all sufficiently large integral truncations. The
same choice works for every subsequent choice of the prime superset.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {s : Size} {D R L H : ℕ} {A : Layout s} {t : A.Piece → ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

theorem core_ready (s : Size) {ε : ℝ} (he : 0 < ε) :
    ∃ (L : ℕ) (A : Layout s) (t : A.Piece → ℕ), 0 < L ∧ A.Rational ∧
      A.Carries t (limit s) L ∧ A.Narrow ∧ A.Enough t ∧ |Trace.energy (limit s) L| < ε := by
  let _ : NeZero (limit s) := ⟨by unfold limit;omega⟩
  obtain ⟨L,hl,hε⟩ := ((eventually_gt_atTop 0).and (Trace.small_energy (limit s) he)).exists
  let K := limit s * L + 1
  have hk : limit s ≤ K := (Nat.le_mul_of_pos_right _ hl).trans (Nat.le_succ _)
  let A := Layout.make s K (by exact_mod_cast hk) (Layout.integers K ∪ ∅)
  let t (I : A.Piece) := ⌊I.val.lo⌋₊ % limit s
  have hi : Layout.integers A.domain.hi ⊆ A.extra := subset_union_left
  have hc : A.Carries t (limit s) L := by
    refine ⟨rfl,fun z hz => ?_⟩
    obtain ⟨I,hI,hzI⟩ := A.cells.cover z hz
    let J : A.Piece := ⟨I,hI⟩
    rw [Layout.amplitude,A.step_here t (I:=J) hzI,Trace.carry,
      Layout.floor_const hi (I:=J) hzI I.lo_mem]
  exact ⟨L,A,t,hl,Layout.make_rational hk ∅ (by simp),hc,A.narrow hi,hc.enough le_rfl,hε⟩

theorem Plan.larger (p : Plan B D H) (hp : Physical s D) (hr : Resolves A D)
    (hh : A.domain.hi ≤ H) (hc : A.Carries t R L) (ht : A.Enough t)
    (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ F : Layout s, Outer F D H N ∧
      F.Follows (B.common A t F C) D H N (B.scalar D R L C) ∧
      F.Enough (B.common A t F C) ∧
      ∀ S, Trace.Covers S H N →
        |F.gridCharge (B.common A t F C) D H N (B.scalar D R L C) S -
          Trace.energy R L| < ε := by
  have hu : limit s ≤ H := by exact_mod_cast A.high.trans hh
  have hrl : R*L ≤ H := by
    have : R*L+1 ≤ H := by rw [hc.1] at hh;exact_mod_cast hh
    omega
  filter_upwards [eventually_gt_atTop 0,p.scalar_small hc hrl C he] with N hn hs
  obtain ⟨F,o⟩ := outer p.resolution hp hu hn
  have hF := p.translated hr o hc (hrl.trans (Nat.le_mul_of_pos_right H hn)) C
  exact ⟨F,o,hF,B.common_enough ht F C,hs F _ hF⟩

#print axioms Plan.larger
#print axioms catalogue
end ErdosWoods.Comparison.Orders.Null
