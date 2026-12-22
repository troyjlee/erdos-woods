import SpectralExchangeBill

/-!
# Intermediate order lists within each of the two phases of a round
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}
variable {E : Type} [Field E] {W : Set (AbsoluteValue E ℝ)} {a : ℝ}

structure Frames (E I : Type) [Field E] (m : ℕ) where
  M : I → Matrix (Rows (2*m)) (Rows (2*m)) E
  R : I → Matrix (Rows (2*m)) (Rows (2*m)) E
  left : ∀ r, R r * M r = 1
  right : ∀ r, M r * R r = 1

def Frames.Bound (F : Frames E I m) (W : Set (AbsoluteValue E ℝ)) (a : ℝ) :=
  ∀ r w, w ∈ W → Controls w (F.M r) a ∧ Controls w (F.R r) a

namespace Schedule
variable (S : Schedule X G I m) (F : Frames E I m) (h k : ℕ)
  (down : Bool) (U : Finset I) (r : I)

def active : Scene E X (Rows (2*m)) where
  order x := S.localRow h k down (decide (S.tag x ∈ U)) x
  rows x := F.M (S.tag x)

def stage (h k : ℕ) : Scene E X (Rows (2*m)) where
  order := S.list h k
  rows x := F.M (S.tag x)

theorem initial : S.active F h k down ∅ = S.stage F (if down then k else h) h := by
  cases down <;> simp [active,stage,localRow]

theorem final [Fintype I] : S.active F h k down univ = S.stage F k (if down then k else h) := by
  cases down <;> simp [active,stage,localRow]

def part := {x | S.tag x = r}

theorem change :
    Exchange.next (S.active F h k down U) (S.auxiliary h k down true r) (S.part r) =
    S.active F h k down (insert r U) := by
  unfold Exchange.next active
  congr 1
  funext x i
  by_cases he : S.tag x = r <;> simp [auxiliary,part,he]

theorem removed (hr : r ∉ U) :
    Exchange.displaced (S.active F h k down U) (S.auxiliary h k down true r) (S.part r) =
    S.auxiliary h k down false r := by
  funext x i
  by_cases he : S.tag x = r <;> simp [Exchange.displaced,active,auxiliary,part,he,hr]

variable {h k}

theorem rise_in (hr : r ∉ U) (hk : h ≤ k) :
    ∀ x ∈ S.part r, (S.active F h k false U).order x ≤ S.auxiliary h k false true r x := by
  intro x hx i
  have he : S.tag x = r := hx
  simp only [active,auxiliary,he,hr,localRow,Bool.false_eq_true,false_or,false_and,
    decide_false,ite_true,ite_false,list]
  exact Nat.add_le_add_left (raise hk i) _

theorem fall_in (hr : r ∉ U) (hk : h ≤ k) :
    ∀ x ∈ S.part r, S.auxiliary h k true true r x ≤ (S.active F h k true U).order x := by
  intro x hx i
  have he : S.tag x = r := hx
  simp [active,auxiliary,he,hr,localRow,list]
  exact lower hk i

theorem rise_out (h k : ℕ) :
    ∀ x ∉ S.part r, ∀ i j,
      S.auxiliary h k false true r x i ≤ (S.active F h k false U).order x j := by
  intro x hx i j
  have he : S.tag x ≠ r := hx
  simp [active,auxiliary,he,localRow,list,outside]
  split
  · exact (stage_bounds _ _ _ _ _).1
  · exact Nat.zero_le _

theorem fall_out (h k : ℕ) :
    ∀ x ∉ S.part r, ∀ i j,
      (S.active F h k true U).order x i ≤ S.auxiliary h k true true r x j := by
  intro x hx i j
  have he : S.tag x ≠ r := hx
  simp [active,auxiliary,he,localRow,list,outside]
  by_cases hg : S.group x = S.owner r
  · rw [ite_eq_left hg]
    exact (stage_bounds _ _ _ _ _).2
  · rw [ite_eq_right hg]
    exact (ceiling _ _ _ _ _).trans (S.cap x)

#print axioms removed
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
