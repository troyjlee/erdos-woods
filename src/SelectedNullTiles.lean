import SelectedNullFront
import SelectedNullPulse

/-!
# Rational binary leaves

There are only two kinds of leaf. Ordinary addition carries give
the principal mode. A carry between a frequency and a fixed quarter
shift separates conjugates. Both are binary and vanish below 1.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def RatVal (r : ℝ) := ∃ a : ℚ, (a:ℝ) = r

namespace RatVal

variable {r s : ℝ}
theorem nat (n : ℕ) : RatVal n := ⟨n,by simp⟩
theorem int (n : ℤ) : RatVal n := ⟨n,by simp⟩
theorem one : RatVal 1 := ⟨1,by simp⟩
theorem zero : RatVal 0 := ⟨0,by simp⟩

theorem add (h : RatVal r) (k : RatVal s) : RatVal (r+s) := by
  obtain ⟨p,rfl⟩ := h; obtain ⟨q,rfl⟩ := k; exact ⟨p+q,by simp⟩

theorem mul (h : RatVal r) (k : RatVal s) : RatVal (r*s) := by
  obtain ⟨p,rfl⟩ := h; obtain ⟨q,rfl⟩ := k; exact ⟨p*q,by simp⟩

theorem div (h : RatVal r) (k : RatVal s) : RatVal (r/s) := by
  obtain ⟨p,rfl⟩ := h; obtain ⟨q,rfl⟩ := k; exact ⟨p/q,by simp⟩

theorem abs (h : RatVal r) : RatVal |r| := by
  obtain ⟨p,rfl⟩ := h; exact ⟨|p|,by simp⟩

theorem frac (h : RatVal r) (hr : 0 ≤ r) :
    ∃ p q : ℕ, 0 < q ∧ r = p/q := by
  obtain ⟨p,rfl⟩ := h
  have hp : 0 ≤ p := by exact_mod_cast hr
  refine ⟨p.num.toNat,p.den,p.den_pos,?_⟩
  have eq : (p.num.toNat:ℝ) = ↑p.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
  rw [eq]
  exact (Rat.cast_def p)

end RatVal

abbrev Law := Bool → ℝ → ℝ

def rise (r : ℝ) (x : ℝ) := (⌊r*x⌋₊:ℝ)

def addition (r s : ℝ) (x : ℝ) := rise (r+s) x - rise r x - rise s x

def quarter (b c : Bool) : ℝ := if b = c then 3/4 else 1/4

def shifted (b c : Bool) (x : ℝ) := (⌊x/4+quarter b c⌋₊:ℝ) - (⌊x/4⌋₊:ℝ)

inductive Tile where
  | add (r s : ℝ) (qr : RatVal r) (qs : RatVal s) (hr : 0 ≤ r) (hs : 0 ≤ s)
      (cap : r+s ≤ 1)
  | side (b : Bool) (r : ℝ) (qr : RatVal r) (hr : 0 < r) (cap : r ≤ 1)

namespace Tile

def value : Tile → Law
  | .add r s .. => fun _ x => addition r s x
  | .side b r .. => fun c x => shifted b c (r*x)

def flip : Tile → Tile
  | .add r s qr qs hr hs cap => .add r s qr qs hr hs cap
  | .side b r qr hr cap => .side (!b) r qr hr cap

theorem flip_eq (a : Tile) (c : Bool) (x : ℝ) : a.flip.value c x = a.value (!c) x := by
  cases a with
  | add => rfl
  | side b => cases b <;> cases c <;> rfl

theorem quarter_le (b c : Bool) : 0 ≤ quarter b c ∧ quarter b c ≤ 3/4 := by
  unfold quarter;split <;> norm_num

private theorem floor_bit {r s : ℝ} (h : 0 ≤ r) (k : 0 ≤ s) :
    ⌊r+s⌋₊ = ⌊r⌋₊+⌊s⌋₊ ∨ ⌊r+s⌋₊ = ⌊r⌋₊+⌊s⌋₊+1 := by
  have h₁ : ⌊r⌋₊+⌊s⌋₊ ≤ ⌊r+s⌋₊ := Nat.le_floor (by push_cast;linarith [Nat.floor_le h,Nat.floor_le k])
  have h₂ : ⌊r+s⌋₊ < ⌊r⌋₊+⌊s⌋₊+2 := (Nat.floor_lt (by positivity)).mpr
    (by push_cast;linarith [Nat.lt_floor_add_one r,Nat.lt_floor_add_one s])
  omega

theorem bit (a : Tile) (c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    a.value c x = 0 ∨ a.value c x = 1 := by
  cases a with
  | add r s qr qs hr hs =>
    simp only [value,addition,rise,add_mul]
    rcases floor_bit (mul_nonneg hr hx) (mul_nonneg hs hx) with e|e
    · left;rw [e];push_cast;ring
    · right;rw [e];push_cast;ring
  | side b r qr hr =>
    have e := floor_bit (show 0 ≤ r*x/4 by positivity) (quarter_le b c).1
    rw [Nat.floor_eq_zero.mpr (show quarter b c < 1 by linarith [(quarter_le b c).2]),Nat.add_zero] at e
    simp only [value,shifted]
    rcases e with e|e
    · left;rw [e];ring
    · right;rw [e];push_cast;ring

theorem below (a : Tile) (c : Bool) {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    a.value c x = 0 := by
  cases a with
  | add r s qr qs hr hs cap =>
    have hm : (r+s)*x < 1 := (mul_le_of_le_one_left hx cap).trans_lt h
    have er : r*x < 1 := (mul_le_mul_of_nonneg_right (by linarith : r ≤ r+s) hx).trans_lt hm
    have es : s*x < 1 := (mul_le_mul_of_nonneg_right (by linarith : s ≤ r+s) hx).trans_lt hm
    simp [value,addition,rise,Nat.floor_eq_zero.mpr hm,Nat.floor_eq_zero.mpr er,Nat.floor_eq_zero.mpr es]
  | side b r qr hr cap =>
    have h' := (mul_le_of_le_one_left hx cap).trans_lt h
    have hq := (quarter_le b c).2
    simp [value,shifted,Nat.floor_eq_zero.mpr (by linarith : r*x/4+quarter b c < 1),
      Nat.floor_eq_zero.mpr (by linarith : r*x/4 < 1)]

end Tile

def tiles (L : List Tile) (c : Bool) (x : ℝ) := (L.map fun a => a.value c x).sum

theorem tiles_append (L M : List Tile) (c : Bool) (x : ℝ) :
    tiles (L++M) c x = tiles L c x + tiles M c x := by simp [tiles]

def Built (f : Law) : Prop :=
  ∃ L M : List Tile, ∀ c x, 0 ≤ x → f c x = tiles L c x - tiles M c x

namespace Built
variable {f g : Law}

theorem zero : Built (fun _ _ => 0) := ⟨[],[],by simp [tiles]⟩

theorem single (t : Tile) : Built t.value := ⟨[t],[],by simp [tiles]⟩

theorem congr (h : Built f) (e : ∀ c x, 0 ≤ x → f c x = g c x) : Built g := by
  obtain ⟨L,M,h⟩ := h
  exact ⟨L,M,fun c x hx => (e c x hx).symm.trans (h c x hx)⟩

theorem add (h : Built f) (k : Built g) : Built (fun c x => f c x + g c x) := by
  obtain ⟨L,M,h⟩ := h; obtain ⟨N,O,k⟩ := k
  exact ⟨L++N,M++O,fun c x hx => by dsimp only;rw [h c x hx,k c x hx,tiles_append,tiles_append];ring⟩

theorem sub (h : Built f) (k : Built g) : Built (fun c x => f c x - g c x) := by
  obtain ⟨L,M,h⟩ := h; obtain ⟨N,O,k⟩ := k
  exact ⟨L++O,M++N,fun c x hx => by dsimp only;rw [h c x hx,k c x hx,tiles_append,tiles_append];ring⟩

theorem copies (h : Built f) (n : ℕ) : Built (fun c x => n*f c x) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => exact (ih.add h).congr fun c x _ => by push_cast;ring

end Built
end ErdosWoods.Comparison.Orders.Null
