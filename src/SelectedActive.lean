import SelectedCuts
import Grid.Comparison.SixIntegralLayers

/-!
# Locating a request in its coefficient column

At a fixed frequency the intervals for a single column are disjoint.
The lookup uses the half-open intervals of the actual test panels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open ErdosWoods.Comparison.Four.Spectral Finset
open scoped Classical

variable {s : Size} {p : Nat.Primes} {b : Bool} {i : ℕ} {u v z : ℝ} {x : Slot}

def hit (s : Size) (b : Bool) (z : ℝ) (x : Slot) :=
  x ∈ s.slots ∧ x.k = power b ∧ z ∈ Set.Ico (x.a:ℝ) x.b

theorem hit_unique {y : Slot} (hx : hit s b z x) (hy : hit s b z y) : x = y := by
  have hk := hx.2.1.trans hy.2.1.symm
  have h₁ : x.a < y.b := by exact_mod_cast hx.2.2.1.trans_lt hy.2.2.2
  have h₂ : y.a < x.b := by exact_mod_cast hy.2.2.1.trans_lt hx.2.2.2
  rw [Slot.a,Slot.b] at h₁ h₂
  obtain ⟨xk,xi⟩ := x
  obtain ⟨yk,yi⟩ := y
  simp only at hk h₁ h₂
  rw [show xk = yk from hk, show xi = yi by omega]

def lookup (s : Size) (b : Bool) (z : ℝ) : Option Slot :=
  if h : ∃ x, hit s b z x then some h.choose else none

theorem lookup_some : lookup s b z = some x ↔ hit s b z x := by
  unfold lookup
  split
  · rename_i h
    exact ⟨fun e => (Option.some.inj e) ▸ h.choose_spec,
      fun hx => congrArg some (hit_unique h.choose_spec hx)⟩
  · rename_i h
    exact iff_of_false (by simp) (fun hx => h ⟨_,hx⟩)

theorem lookup_none : lookup s b z = none ↔ ∀ x, ¬ hit s b z x := by
  unfold lookup
  split
  · rename_i h
    exact iff_of_false (by simp) (fun h' => h' _ h.choose_spec)
  · rename_i h
    exact iff_of_true rfl (fun x hx => h ⟨x,hx⟩)

def active (s : Size) (p : Nat.Primes) (b : Bool) (i : ℕ) (u : ℝ) : Option Slot :=
  lookup s b ((p.val:ℝ)^i*u)

theorem active_some : active s p b i u = some x ↔
    x ∈ s.slots ∧ x.k = power b ∧ (p.val:ℝ)^i*u ∈ Set.Ico (x.a:ℝ) x.b := lookup_some

theorem active_none : active s p b i u = none ↔
    ∀ x ∈ s.slots, x.k = power b → (p.val:ℝ)^i*u ∉ Set.Ico (x.a:ℝ) x.b := by
  rw [active,lookup_none]
  simp only [hit,not_and]

theorem Clean.active {extra : Finset ℝ} {I : OAI.NumberTheory.Beal.Band}
    (h : Clean (cuts s p extra) I) (hu : u ∈ I) (hv : v ∈ I)
    (hi : i < 10) (b : Bool) : active s p b i u = active s p b i v := by
  cases lhs : Haar.active s p b i u with
  | none =>
    symm
    rw [active_none]
    exact fun y hy hk hz => (active_none.mp lhs) _ hy hk ((h.slot hu hv hi hy).mpr hz)
  | some y =>
    obtain ⟨hy,hk,hz⟩ := active_some.mp lhs
    exact (active_some.mpr ⟨hy,hk,(h.slot hu hv hi hy).mp hz⟩).symm

theorem slots_nodup (s : Size) : s.slots.Nodup := by
  cases s <;> decide +kernel

theorem slot_edges (hx : x ∈ s.slots) :
    1 ≤ (x.a:ℝ) ∧ (x.a:ℝ) ≤ (x.b:ℝ) ∧ (x.b:ℝ) ≤ limit s := by
  obtain ⟨ha,hl,hr⟩ := Slot.edges hx
  constructor
  · exact_mod_cast ha
  constructor
  · exact_mod_cast (hl.trans hr).le
  have h := Slot.ranges hx
  have hm : 0 < s.number := by cases s <;> decide
  exact_mod_cast show x.b ≤ limit s by unfold Slot.b limit; omega

end ErdosWoods.Comparison.Orders.Haar
