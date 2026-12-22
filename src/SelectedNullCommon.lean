import SelectedNullPanel

/-!
# The common scalar order on the expanded layout

Retain the first trace only on its original domain. Every auxiliary
order sees the same additional order C times the fixed principal
profile on the entire expanded domain.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {s : Size} {D R L H N : ℕ} {A F : Layout s} {t : A.Piece → ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

def Book.common (B : Book Y) (A : Layout s) (t : A.Piece → ℕ) (F : Layout s)
    (C : ℕ) (I : F.Piece) := A.step t I.val.lo + C * B.principal I.val.lo

theorem Book.common_enough (B : Book Y) (ht : A.Enough t) (F : Layout s) (C : ℕ) :
    F.Enough (B.common A t F C) := by
  intro a
  let z := a.2.val.lo
  have he := F.main_at a a.2.val.lo_mem
  rw [he]
  by_cases h : z < A.domain.hi
  · have hx : z ∈ A.domain :=
      ⟨A.start.le.trans (F.start.ge.trans (F.cells.under _ a.2.property a.2.val.lo_mem).1),h⟩
    obtain ⟨I,hi,hz⟩ := A.cells.cover z hx
    let y : A.Label := (a.1,⟨I,hi⟩)
    have hh := ht y
    rw [A.main_at y hz] at hh
    change Haar.order s a.1 z ≤ 2*(A.step t z + C * B.principal z)
    rw [A.step_here t (I:=y.2) hz]
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [Haar.order_zero _ (A.high.trans (le_of_not_gt h))]
  exact Nat.zero_le _

namespace Plan
variable (p : Plan B D H)
include p

theorem common_here (hr : Resolves A D) (o : Outer F D H N) (t : A.Piece → ℕ) (C : ℕ)
    {I : F.Piece} {x : ℝ} (hx : x ∈ I.val) :
    B.common A t F C I = A.step t x + C * B.principal x := by
  have h := (I.val.mem_pos hx).le
  have e := (o.level I _ hx).symm
  rw [Book.common,hr.step p.resolution t I.val.pos.le h e,
    p.principal_cell I.val.pos.le h e]

theorem translated (hr : Resolves A D) (o : Outer F D H N)
    (hc : A.Carries t R L) (hH : R*L ≤ H*N) (C : ℕ) :
    F.Follows (B.common A t F C) D H N (B.scalar D R L C) := by
  refine ⟨p.resolution,o.finish,fun _ => B.scalar_low R L C,fun z => ?_⟩
  have hbg : grid D (D*H*N) (B.background D C) z =
      if z ∈ F.domain then C*(B.principal z:ℝ) else 0 :=
    o.window (v:=fun x => C*(B.principal x:ℝ))
      (fun _ h e => by simp [B.principal_low h e])
      (fun x h e => by simp [p.principal_blank N h e])
      (fun x h => by rw [Book.background,p.principal_at h]) z
  have ho : grid D (D*H*N) (original D R L) z = A.amplitude t z := by
    rw [original_grid p.resolution hH,(hc.regrid p.resolution).hits,original_grid p.resolution le_rfl]
  have hs (u v : ℕ → ℝ) : grid D (D*H*N) (u+v) z =
      grid D (D*H*N) u z + grid D (D*H*N) v z := by
    unfold grid;split <;> simp
  rw [Book.scalar,hs,hbg,ho]
  by_cases hz : z ∈ F.domain
  · obtain ⟨I,hI,hzI⟩ := F.cells.cover z hz
    let J : F.Piece := ⟨I,hI⟩
    rw [ite_eq_left hz,Layout.amplitude,Layout.amplitude,
      F.step_here _ (I:=J) hzI,p.common_here hr o t C (I:=J) hzI]
    push_cast
    ring
  have h₀ (A' : Layout s) (g : A'.Piece → ℕ) (h : z ∉ A'.domain) :
      A'.amplitude g z = 0 := by
    have he : A'.step g z = 0 :=
      sum_eq_zero fun I _ => ite_eq_right fun hi => h (A'.cells.under _ I.property hi)
    rw [Layout.amplitude,he,Nat.cast_zero]
  have hn : z ∉ A.domain := by
    intro h
    apply hz
    rw [Band.mem_iff,F.start,o.finish]
    exact ⟨A.start.ge.trans h.1,h.2.trans_le (by rw [hc.1];exact_mod_cast Nat.succ_le_succ hH)⟩
  rw [ite_eq_right hz,h₀ A t hn,h₀ F _ hz,zero_add]

end Plan

end ErdosWoods.Comparison.Orders.Null
