import SelectedNullLattice

/-!
# Extended scalar profiles on the physical layout

The final unit interval of the integral truncation is blank, even on
a finer grid. Hence every panel sum can be evaluated at D H N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount OAI.NumberTheory.Beal ErdosWoods.Comparison.Four.Spectral
variable {s : Size} {D H N : ℕ} {A F : Layout s} {Y : Type} [Fintype Y] {B : Book Y}

namespace Outer
variable (o : Outer F D H N)
include o

theorem window {f : ℕ → ℝ} {v : ℝ → ℝ}
    (hlo : ∀ z, 0 ≤ z → z < 1 → v z = 0)
    (hhi : ∀ z : ℝ, ↑(H*N:ℕ) ≤ z → z < ↑(H*N:ℕ)+1 → v z = 0)
    (he : ∀ z : ℝ, 0 ≤ z → f ⌊D*z⌋₊ = v z) (z : ℝ) :
    grid D (D*H*N) f z = if z ∈ F.domain then v z else 0 := by
  have hd : (0:ℝ) < D := by exact_mod_cast o.resolution
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast o.resolution
  have hleft (h : 1 ≤ (D:ℝ)*z) : 0 ≤ z := nonneg_of_mul_nonneg_right (zero_le_one.trans h) hd
  have hh (h : D*z < ↑(D*H*N+1:ℕ)) : z < F.domain.hi := by
    rw [o.finish,← mul_lt_mul_iff_right₀ hd]
    refine h.trans_le ?_
    exact_mod_cast (show D*H*N+1 ≤ D*(H*N+1) from by
      rw [mul_add,mul_one,← mul_assoc]
      exact Nat.add_le_add_left o.resolution _)
  rw [grid]
  by_cases hm : z ∈ F.domain
  · have h₁ : 1 ≤ z := F.start.ge.trans hm.1
    have h₂ := F.domain.mem_pos hm
    rw [ite_eq_left hm,ite_and,ite_eq_left (one_le_mul_of_one_le_of_one_le hd' h₁),he z h₂.le]
    split
    · rfl
    next h =>
      symm
      refine hhi z ?_ ?_
      · rw [← mul_le_mul_iff_right₀ hd]
        have := not_lt.mp h
        push_cast at this ⊢
        linarith
      · simpa only [o.finish,Nat.cast_add,Nat.cast_one] using hm.2
  rw [ite_eq_right hm]
  split
  · next h =>
    have hl : z < 1 := lt_of_not_ge fun e => hm ⟨F.start.le.trans e,hh h.2⟩
    exact (he z (hleft h.1)).trans (hlo _ (hleft h.1) hl)
  rfl

theorem profile {v : ℝ → ℝ} {f : ℕ → ℝ}
    (hlo : ∀ z, 0 ≤ z → z < 1 → v z = 0)
    (hhi : ∀ z : ℝ, ↑(H*N:ℕ) ≤ z → z < ↑(H*N:ℕ)+1 → v z = 0)
    (he : ∀ z : ℝ, 0 ≤ z → f ⌊D*z⌋₊ = v z) :
    Represents D (D*H*N) f univ
      (fun I : F.Piece => I.val.lo) (fun I => I.val.hi) (fun I => v I.val.lo) := by
  refine ⟨by exact_mod_cast o.resolution,fun I _ => I.val.lt,fun z => ?_⟩
  rw [o.window hlo hhi he]
  by_cases hz : z ∈ F.domain
  · obtain ⟨I,hI,hzI⟩ := F.cells.cover z hz
    let J : F.Piece := ⟨I,hI⟩
    have e := F.step_here (fun I => v I.val.lo) (I:=J) hzI
    rw [ite_eq_left hz]
    simp only [Layout.step,Band.mem_iff,Set.mem_Ico] at e ⊢
    refine e.trans ?_
    rw [← he _ J.val.pos.le,← he _ (F.domain.mem_pos hz).le,o.level J z hzI]
  rw [ite_eq_right hz]
  exact sum_eq_zero fun I _ => ite_eq_right fun hi => hz (F.cells.under _ I.property hi)

end Outer

namespace Plan

variable (p : Plan B D H)
include p

omit [Fintype Y] in
theorem tile_profile (o : Outer F D H N) (l : B.Label) (c : Bool) :
    Represents D (D*H*N) (fun n => (B.tile l).value c (n/D)) univ
      (fun I : F.Piece => I.val.lo) (fun I => I.val.hi)
      (fun I => (B.tile l).value c I.val.lo) :=
  o.profile (fun _ hx h => (B.tile l).below c hx h) (fun _ => p.blank l N c)
    fun x hx => ((p.regular l).regular c x hx).symm

theorem recipe_profile (o : Outer F D H N) (q : B.Label → ℝ) (k : Mode) :
    Represents D (D*H*N) (project (B.recipe q) D k) univ
      (fun I : F.Piece => I.val.lo) (fun I => I.val.hi)
      (fun I => (B.recipe q true I.val.lo + k.sign*B.recipe q false I.val.lo)/2) := by
  refine o.profile (v:=fun x => (B.recipe q true x + k.sign*B.recipe q false x)/2) ?_ ?_ ?_
  · intro z hz he
    simp [Book.recipe,Tile.below _ _ hz he]
  · intro z hz he
    simp [Book.recipe,fun l c => p.blank l N c hz he]
  intro z hz
  have hh (c : Bool) : B.recipe q c (⌊D*z⌋₊/D) = B.recipe q c z := by
    exact sum_congr rfl fun l _ => congrArg (q l * ·) ((p.regular l).regular c z hz).symm
  rw [project,hh,hh]

end Plan
end ErdosWoods.Comparison.Orders.Null
