import SelectedNullRaise

/-!
# Correcting a signed realization without altering the core

Use two dyadic digit sums with the same period. The cheap one settles
all possible debts above AT. Only a small multiple of the other is
needed from T to AT, by uniform cancellation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def exterior (U : ℝ) (f : Law) (c : Bool) (x : ℝ) :=
  if U ≤ x then f c x else 0

structure Controlled (U : ℝ) (T S m n : ℕ) (f : Law) : Prop where
  inside : ∀ c (x : ℝ), 0 ≤ x → x < T → 0 ≤ f c x
  outside : ∀ c (x : ℝ), U ≤ x → x < T → f c x = 0
  near : ∀ c (x : ℝ), 0 ≤ x → x ≤ S → |f c x| ≤ m
  far : ∀ c (x : ℝ), 0 ≤ x → |f c x| ≤ n

theorem Controlled.cost {U : ℝ} {T S m n : ℕ} {f : Law} (h : Controlled U T S m n f)
    (hT : 0 < T) (hS : T ≤ S) :
    Cheap (exterior U f) (m*(1/(T:ℝ))+n*(1/(S:ℝ))) := by
  have ht := (Cheap.cut (by exact_mod_cast hT : 0 < (T:ℝ))).times (Nat.cast_nonneg (α:=ℝ) m)
  have hs := (Cheap.cut (by exact_mod_cast hT.trans_le hS : 0 < (S:ℝ))).times (Nat.cast_nonneg (α:=ℝ) n)
  refine (ht.add hs).mono ?_
  intro c x hx
  have hn : 0 ≤ (n:ℝ)*(if (S:ℝ) ≤ x then (1:ℝ) else 0) := by split <;> positivity
  dsimp only [exterior]
  split
  · next hu =>
    by_cases ht' : (T:ℝ) ≤ x
    · rw [ite_eq_left ht',mul_one]
      split
      · simp only [mul_one]
        exact (le_abs_self _).trans ((h.far c x hx).trans (le_add_of_nonneg_left (by positivity)))
      next e =>
        rw [mul_zero,add_zero]
        exact (le_abs_self _).trans (h.near c x hx (le_of_not_ge e))
    rw [h.outside c x hu (lt_of_not_ge ht'),ite_eq_right ht',mul_zero,zero_add]
    exact hn
  · split <;> exact add_nonneg (by positivity) hn

theorem Controlled.lift {U : ℝ} {T S m n : ℕ} {f : Law} (h : Controlled U T S m n f)
    (hf : Built f) (hT : 2 ≤ T) (hS : T ≤ S) :
    ∃ g : Law, Built g ∧ (∀ c x, 0 ≤ x → 0 ≤ g c x) ∧
      (∀ c (x : ℝ), 0 ≤ x → x ≤ T/2 → g c x = f c x) ∧
      Cheap (exterior U g) (5*m/T+5*n/S) := by
  obtain ⟨P,hp,hr⟩ := hf.repeats S
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hs : (T:ℝ) ≤ S := by exact_mod_cast hS
  obtain ⟨a,ha⟩ := shield ht (by exact_mod_cast hS.trans_lt hp : (T:ℝ) < P)
  obtain ⟨b,hb⟩ := shield (ht.trans hs) (by exact_mod_cast hp : (S:ℝ) < P)
  let g : Law := fun c x => f c x + m*a c x + n*b c x
  have rep : Repeats g P := (hr.add (ha.repeats.times m)).add (hb.repeats.times n)
  refine ⟨g,(hf.add (ha.built.copies m)).add (hb.built.copies n),
    rep.nonneg (by omega) ?_,?_,?_⟩
  · intro c x hx hP
    have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (ha.nonneg c x hx)
    have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (hb.nonneg c x hx)
    unfold g
    rcases lt_or_ge x T with h'|h'
    · exact add_nonneg (add_nonneg (h.inside c x hx h') h₁) h₂
    rcases lt_or_ge x S with h''|h''
    · have := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) (ha.pays c x h' hP)
      linarith [(abs_le.mp (h.near c x hx h''.le)).1]
    have := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) (hb.pays c x h'' hP)
    linarith [(abs_le.mp (h.far c x hx)).1]
  · intro c x hx h'
    simp [g,ha.clear c x hx h',hb.clear c x hx (by linarith)]
  have hc := (h.cost (by omega) hS).add (ha.cheap.times (Nat.cast_nonneg (α:=ℝ) m))
  have hd := hc.add (hb.cheap.times (Nat.cast_nonneg (α:=ℝ) n))
  refine (hd.bound (δ:=5*m/T+5*n/S) (by apply le_of_eq; ring)).mono ?_
  intro c x hx
  dsimp only [exterior,g]
  split
  · exact le_rfl
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (ha.nonneg c x hx)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (hb.nonneg c x hx)
  exact add_nonneg (add_nonneg le_rfl h₁) h₂

end ErdosWoods.Comparison.Orders.Null
