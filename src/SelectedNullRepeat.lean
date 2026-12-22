import SelectedNullRealize

/-!
# Extending positivity from one period

Rational binary profiles have a common positive integral period.
Only nonnegative frequencies are used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def Repeats (f : Law) (P : ℕ) :=
  ∀ c x, 0 ≤ x → f c (x+P) = f c x

namespace Repeats
variable {f g : Law} {P Q : ℕ}

theorem mul (h : Repeats f P) (k : ℕ) : Repeats f (P*k) := by
  induction k with
  | zero => intro c x hx;simp
  | succ k ih =>
    intro c x hx
    rw [Nat.mul_succ,Nat.cast_add,← add_assoc,h c _ (by positivity),ih _ _ hx]

theorem dvd (h : Repeats f P) (d : P ∣ Q) : Repeats f Q := by
  obtain ⟨k,rfl⟩ := d
  exact h.mul k

theorem add (h : Repeats f P) (k : Repeats g P) :
    Repeats (fun c x => f c x + g c x) P := by
  intro c x hx
  dsimp only
  rw [h _ _ hx,k _ _ hx]

theorem sub (h : Repeats f P) (k : Repeats g P) :
    Repeats (fun c x => f c x - g c x) P := by
  intro c x hx
  dsimp only
  rw [h _ _ hx,k _ _ hx]

theorem times (h : Repeats f P) (a : ℝ) :
    Repeats (fun c x => a * f c x) P := by
  intro c x hx
  dsimp only
  rw [h _ _ hx]

theorem nonneg (h : Repeats f P) (hp : 0 < P)
    (hf : ∀ c (x : ℝ), 0 ≤ x → x < P → 0 ≤ f c x) (c : Bool) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ f c x := by
  let k := ⌊x/P⌋₊
  have hk : (k:ℝ) * P ≤ x :=
    (le_div_iff₀ (by positivity : 0 < (P:ℝ))).mp (Nat.floor_le (by positivity))
  have hh : x < ((k:ℝ)+1)*P :=
    (div_lt_iff₀ (by positivity : 0 < (P:ℝ))).mp (Nat.lt_floor_add_one _)
  have hx' : 0 ≤ x-↑(P*k:ℕ) := by push_cast;linarith
  have e := h.mul k c _ hx'
  rw [sub_add_cancel] at e
  rw [e]
  exact hf c _ hx' (by push_cast;linarith)

end Repeats

theorem rise_period {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) {P k : ℕ} (h : r*P = k) :
    rise r (x+P) = rise r x + k := by
  rw [rise,rise,mul_add,h,Nat.floor_add_natCast (by positivity),Nat.cast_add]

theorem addition_period {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {P k l : ℕ} (h : r*P = k) (g : s*P = l) :
    Repeats (fun _ x => addition r s x) P := by
  intro _ x hx
  dsimp only [addition]
  have hh : (r+s)*P = (↑(k+l:ℕ):ℝ) := by rw [add_mul,h,g,Nat.cast_add]
  rw [rise_period (by positivity) hx hh,rise_period hr hx h,rise_period hs hx g]
  push_cast
  ring

theorem Tile.repeats (a : Tile) : ∃ P : ℕ, 0 < P ∧ Repeats a.value P := by
  cases a with
  | add r s qr qs hr hs cap =>
    obtain ⟨i,j,hj,ej⟩ := qr.frac hr
    obtain ⟨k,l,hl,el⟩ := qs.frac hs
    refine ⟨j*l,by positivity,addition_period hr hs (k:=i*l) (l:=k*j) ?_ ?_⟩
    · rw [ej];push_cast;field_simp
    rw [el];push_cast;field_simp
  | side b r qr hr cap =>
    obtain ⟨i,j,hj,ej⟩ := qr.frac hr.le
    refine ⟨4*j,by positivity,fun c x hx => ?_⟩
    have h : r*(x+↑(4*j:ℕ))/4 = r*x/4+i := by rw [ej];push_cast;field_simp
    have := (quarter_le b c).1
    dsimp only [value,shifted]
    rw [h,add_right_comm (r*x/4) (i:ℝ),Nat.floor_add_natCast (by positivity),
      Nat.floor_add_natCast (by positivity)]
    push_cast
    ring

theorem tiles_repeats (L : List Tile) : ∃ P : ℕ, 0 < P ∧ Repeats (tiles L) P := by
  induction L with
  | nil => exact ⟨1,by decide,fun _ _ _ => rfl⟩
  | cons a L ih =>
    obtain ⟨P,hP,h⟩ := a.repeats
    obtain ⟨Q,hQ,k⟩ := ih
    exact ⟨P*Q,by positivity,(h.mul Q).add (k.dvd (dvd_mul_left _ _))⟩

theorem Built.repeats {f : Law} (hf : Built f) (B : ℕ) :
    ∃ P : ℕ, B < P ∧ Repeats f P := by
  obtain ⟨L,M,he⟩ := hf
  obtain ⟨P,hP,h⟩ := tiles_repeats L
  obtain ⟨Q,hQ,k⟩ := tiles_repeats M
  let R := P*Q*(B+1)
  have hR : B < R := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by positivity))
  have hh := ((h.mul Q).sub (k.dvd (dvd_mul_left Q P))).mul (B+1)
  refine ⟨R,hR,fun c x hx => ?_⟩
  rw [he c _ (by positivity),he c _ hx]
  exact hh c x hx

end ErdosWoods.Comparison.Orders.Null
