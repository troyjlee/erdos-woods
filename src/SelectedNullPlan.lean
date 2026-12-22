import SelectedNullAligned
import SelectedNullWidths
import SelectedNullGrid

/-!
# A single mesh and a single period for the whole alphabet

Both are chosen before any multiplicities, symmetric degrees or
truncation lengths. Either can be required to be a multiple of any
prescribed positive integer. All endpoints of the rational core
can be included.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Discount ErdosWoods.Comparison.Four.Spectral
variable {Y : Type} [Fintype Y] {B : Book Y} {D H : ℕ}

structure Plan (B : Book Y) (D H : ℕ) : Prop where
  resolution : 0 < D
  period : 0 < H
  regular : ∀ l, Aligned (B.tile l) D
  repeats : ∀ l, Repeats (B.tile l).value H
  cancels : ∀ l k, Cancels k (project (B.tile l).value D k) (D*H)

theorem Book.mesh (B : Book Y) :
    Multiples (fun D => Multiples (fun H => Plan B D H)) := by
  have ha : Multiples (fun D => ∀ l, Aligned (B.tile l) D) :=
    Multiples.finite fun l => (B.tile l).aligned
  refine ha.imp fun D hd hh => ?_
  have hp (l) : Multiples (Repeats (B.tile l).value) := by
    obtain ⟨P,hP,h⟩ := (B.tile l).repeats
    exact ⟨P,hP,fun _ _ d => h.dvd d⟩
  have hc (l) (k) : Multiples (fun H => Cancels k (project (B.tile l).value D k) (D*H)) := by
    obtain ⟨P,hP,h⟩ := (hh l).quiet k
    exact ⟨P,hP,fun _ hn d => h _ (Nat.mul_pos hd hn) (dvd_mul_of_dvd_right d _)⟩
  have he : Multiples (fun H => ∀ l k, Cancels k (project (B.tile l).value D k) (D*H)) :=
    Multiples.finite fun l => ((hc l .principal).and (hc l .twisted)).imp
      fun _ _ h k => by cases k;exact h.1;exact h.2
  exact ((Multiples.finite hp).and he).imp fun _ hi h => ⟨hd,hi,hh,h.1,h.2⟩

def Node (D : ℕ) (x : ℝ) := ∃ n : ℕ, D*x = n

def Resolves {s : Size} (A : Layout s) (D : ℕ) :=
  ∀ I : A.Piece, Node D I.val.lo ∧ Node D I.val.hi

theorem resolves {s : Size} {A : Layout s} (h : A.Rational) :
    Multiples (Resolves A) :=
  Multiples.finite (A:=fun I : A.Piece => fun D => Node D I.val.lo ∧ Node D I.val.hi)
    fun I => (RatVal.node (h I).1 I.val.pos.le).and (RatVal.node (h I).2 I.val.hi_pos.le)

theorem Book.plan {s : Size} (A : Layout s) (h : A.Rational) (B : Book Y) (R : ℝ) :
    ∃ D H : ℕ, Resolves A D ∧ R < (H:ℝ) ∧ Plan B D H := by
  obtain ⟨D,_,hD,hm⟩ := ((resolves h).and B.mesh).choose
  obtain ⟨H,_,hH,hb⟩ := ((budget R).and hm).choose
  exact ⟨D,H,hD,hH,hb⟩

def Book.recipe (B : Book Y) (q : B.Label → ℝ) (c : Bool) (x : ℝ) :=
  ∑ l, q l * (B.tile l).value c x

theorem Book.recipe_cast (B : Book Y) (q : B.Label → ℕ) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    B.recipe (fun l => q l) c x = ↑(∑ l, q l * (B.tile l).bitAt c x) := by
  rw [recipe,Nat.cast_sum]
  exact sum_congr rfl fun l _ => by rw [Nat.cast_mul,Tile.bitAt_cast _ _ hx]

theorem Book.recipe_project (B : Book Y) (q : B.Label → ℝ) (D : ℕ) (k : Mode) :
    project (B.recipe q) D k = ∑ l, q l • project (B.tile l).value D k := by
  ext n
  simp only [project,recipe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_add_distrib,sum_div]
  exact sum_congr rfl fun l _ => by ring

namespace Plan
variable (p : Plan B D H)

include p in
theorem recipe (q : B.Label → ℝ) (k : Mode) :
    Cancels k (project (B.recipe q) D k) (D*H) := by
  rw [B.recipe_project]
  exact Cancels.sum _ fun l => (p.cancels l k).smul _

omit [Fintype Y]
include p in
theorem blank (l : B.Label) (N : ℕ) (c : Bool) {x : ℝ} (hx : ↑(H*N:ℕ) ≤ x)
    (hx' : x < ↑(H*N:ℕ)+1) : (B.tile l).value c x = 0 := by
  have h := (p.repeats l).mul N c _ (sub_nonneg.mpr hx)
  rw [sub_add_cancel] at h
  exact h.trans ((B.tile l).below c (sub_nonneg.mpr hx) (by linarith))

include p in
theorem cell (l : B.Label) (c : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : ⌊D*x⌋₊ = ⌊D*y⌋₊) : (B.tile l).bitAt c x = (B.tile l).bitAt c y := by
  have h := (p.regular l).regular
  rw [Tile.bitAt,Tile.bitAt,h c _ hx,h c _ hy,e]

end Plan

end ErdosWoods.Comparison.Orders.Null
