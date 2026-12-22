import SelectedNullGenerator

/-!
# One alphabet and one baseline for all requested orders

Each negative occurrence and its mirror are added to every line.
After this common translation, arbitrary bounded orders are realized
by a nonnegative number of copies of a fixed alphabet of binary leaves.
The common profile is the same on both conjugate sides.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def Tile.bitAt (t : Tile) (c : Bool) (x : ℝ) : ℕ :=
  if t.value c x = 1 then 1 else 0

theorem Tile.bitAt_le (t : Tile) (c : Bool) (x : ℝ) : t.bitAt c x ≤ 1 := by
  unfold bitAt;split <;> decide

theorem Tile.bitAt_cast (t : Tile) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (t.bitAt c x : ℝ) = t.value c x := by
  rcases t.bit c hx with h|h <;> simp [bitAt,h]

def total (L : List Tile) (c : Bool) (x : ℝ) :=
  ∑ i : Fin L.length, (L.get i).bitAt c x

theorem total_eq (L : List Tile) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (total L c x:ℝ) = tiles L c x := by
  induction L with
  | nil => simp [total,tiles]
  | cons a L ih =>
    unfold total at *
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,
      Nat.cast_add,Tile.bitAt_cast _ _ hx]
    change a.value c x + (total L c x:ℝ) = _
    unfold total
    rw [ih]
    simp [tiles]

structure Book (Y : Type) where
  credit : Y → List Tile
  debit : Y → List Tile
  valid : ∀ y c x, 0 ≤ x → total (debit y) c x ≤ total (credit y) c x

namespace Book
variable {Y : Type} (B : Book Y)

def gain (y : Y) (c : Bool) (x : ℝ) :=
  total (B.credit y) c x - total (B.debit y) c x

theorem gain_cast (y : Y) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (B.gain y c x:ℝ) = tiles (B.credit y) c x - tiles (B.debit y) c x := by
  rw [gain,Nat.cast_sub (B.valid _ _ _ hx),total_eq _ _ hx,total_eq _ _ hx]

abbrev Leaves (y : Y) :=
  Fin (B.credit y).length ⊕ Fin (B.debit y).length ⊕ Fin (B.debit y).length

abbrev Label := Σ y, B.Leaves y

def tile : B.Label → Tile
  | ⟨y,.inl i⟩ => (B.credit y).get i
  | ⟨y,.inr (.inl i)⟩ => (B.debit y).get i
  | ⟨y,.inr (.inr i)⟩ => ((B.debit y).get i).flip

def copies (m : ℕ) (q : Y → ℕ) : B.Label → ℕ
  | ⟨y,.inl _⟩ => q y
  | ⟨y,.inr (.inl _)⟩ => m - q y
  | ⟨_,.inr (.inr _)⟩ => m

theorem copies_le {m : ℕ} {q : Y → ℕ} (hq : ∀ y, q y ≤ m) (l : B.Label) :
    B.copies m q l ≤ m := by
  obtain ⟨y,i|i|i⟩ := l
  · exact hq y
  · exact Nat.sub_le _ _
  exact le_rfl

variable [Fintype Y]

def principal (x : ℝ) :=
  ∑ y, (total (B.debit y) true x + total (B.debit y) false x)

def apply (q : Y → ℕ) (c : Bool) (x : ℝ) := ∑ y, q y * B.gain y c x

theorem mono {q r : Y → ℕ} (h : q ≤ r) (c : Bool) (x : ℝ) :
    B.apply q c x ≤ B.apply r c x := sum_le_sum fun y _ => Nat.mul_le_mul_right _ (h y)

theorem zero (c : Bool) (x : ℝ) : B.apply 0 c x = 0 := by simp [apply]

theorem single {c : Bool} {x : ℝ} (q : Y → ℕ) (z : Y)
    (h : ∀ y, B.gain y c x = if y = z then 1 else 0) :
    B.apply q c x = q z := by simp [apply,h]

theorem expand {m : ℕ} {q : Y → ℕ} (hq : ∀ y, q y ≤ m) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (∑ l : B.Label, B.copies m q l * (B.tile l).bitAt c x) =
      m * B.principal x + B.apply q c x := by
  rw [Fintype.sum_sigma,principal,apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have e (t : Tile) : t.flip.bitAt c x = t.bitAt (!c) x := by simp [Tile.bitAt,Tile.flip_eq]
  have hj : total (B.debit y) true x + total (B.debit y) false x =
      total (B.debit y) c x + total (B.debit y) (!c) x := by cases c <;> simp [add_comm]
  rw [hj]
  simp only [Fintype.sum_sum_type,copies,tile,e,← mul_sum]
  change q y * total (B.credit y) c x + ((m-q y) * total (B.debit y) c x +
    m * total (B.debit y) (!c) x) = _
  have hv : total (B.credit y) c x = B.gain y c x + total (B.debit y) c x :=
    (Nat.sub_add_cancel (B.valid y c x hx)).symm
  rw [hv,mul_add,mul_add m,← add_assoc,add_assoc (q y * B.gain y c x),← add_mul,
    Nat.add_sub_of_le (hq y)]
  omega

theorem baseline (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (∑ l : B.Label, B.copies 1 0 l * (B.tile l).bitAt c x) = B.principal x := by
  simpa only [one_mul,zero,add_zero] using B.expand (q:=0) (m:=1) (fun _ => Nat.zero_le _) c hx

theorem expand_le {m : ℕ} {q : Y → ℕ} (hq : ∀ y, q y ≤ m) (c : Bool) {x : ℝ}
    (hx : 0 ≤ x) :
    m * B.principal x + B.apply q c x ≤ m * Fintype.card B.Label := by
  rw [← B.expand hq c hx]
  calc
    _ ≤ ∑ _ : B.Label, m := sum_le_sum fun l _ =>
      (Nat.mul_le_mul (B.copies_le hq l) ((B.tile l).bitAt_le c x)).trans (by simp)
    _ = _ := by simp [mul_comm]

theorem apply_le {m : ℕ} {q : Y → ℕ} (hq : ∀ y, q y ≤ m) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    B.apply q c x ≤ m * Fintype.card B.Label :=
  (Nat.le_add_left _ _).trans (B.expand_le hq c hx)

theorem principal_le {x : ℝ} (hx : 0 ≤ x) : B.principal x ≤ Fintype.card B.Label := by
  simpa only [one_mul,zero,add_zero] using
    B.expand_le (m:=1) (q:=0) (fun _ => Nat.zero_le _) true hx

theorem gain_le (y : Y) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    B.gain y c x ≤ Fintype.card B.Label := by
  have h := B.apply_le (m:=1) (q:=fun _ => 1) (fun _ => le_rfl) c hx
  simp only [one_mul,apply] at h
  exact (single_le_sum (f:=fun y => B.gain y c x) (fun _ _ => Nat.zero_le _)
    (mem_univ y)).trans h

end Book

end ErdosWoods.Comparison.Orders.Null
