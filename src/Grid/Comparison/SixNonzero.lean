module

public import Grid.Comparison.SixContact
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonvanishing in the range of the spectral comparison

A small-argument estimate suffices for our applications. Consecutive
coefficients grow by at most 4096, whereas the argument is at most
2^(-36) in absolute value. The constant term thus dominates even in
the negative rows. This avoids a polynomial coprimality argument.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset

def eps (s : Size) : ℚ := 1/2^s.cut

theorem eps_bounds (s : Size) : 0 < eps s ∧ eps s ≤ 1/2^36 := by
  cases s <;> decide +kernel

theorem eps_small (s : Size) : (eps s:ℝ) ≤ 1/2^36 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (eps_bounds s).2
  push_cast at h
  exact h

theorem Ratio.norm_value {r : Ratio} (hr : r.Primitive) {s : Size}
    (h : 2^s.cut * r.a ≤ r.b) : ‖(r.value:ℂ)‖ ≤ (eps s:ℝ) := by
  unfold value eps
  have eq : ‖(Rat.cast (if r.neg then -(r.a : ℚ) else (r.a : ℚ)) : ℂ)‖ = (r.a:ℝ) := by
    split <;> simp
  rw [Rat.cast_div,norm_div,eq,Rat.cast_natCast,Complex.norm_natCast]
  push_cast
  have hb : 0 < (r.b:ℝ) := by exact_mod_cast hr.2.1
  rw [div_le_div_iff₀ hb (by positivity),mul_comm,one_mul]
  exact_mod_cast h

theorem head_dominates (n : ℕ) (f : ℕ → ℂ)
    (h : ∀ i < n, 3*‖f (i+1)‖ ≤ ‖f i‖) :
    2*‖(∑ i ∈ range (n+1), f i) - f 0‖ + ‖f n‖ ≤ ‖f 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := h n (by omega)
    have prev := ih (fun i hi => h _ (by omega))
    rw [sum_range_succ,add_sub_right_comm]
    linarith only [prev,step,norm_add_le ((∑ i ∈ range (n+1), f i) - f 0) (f (n+1))]

namespace Slot
variable {x : Slot} {s : Size}

theorem direct_ne_zero (hx : x ∈ s.slots) {t : ℂ} (ht : ‖t‖ ≤ (eps s:ℝ)) :
    x.direct t ≠ 0 := by
  let f : ℕ → ℂ := fun i => (x.coeff i:ℂ) * t^i
  obtain ⟨h0,_,step⟩ := (checks hx).1
  have cmp (i : ℕ) (hi : i < x.i) : 3*‖f (i+1)‖ ≤ ‖f i‖ := by
    have h : (x.coeff (i+1):ℝ) ≤ 4096*x.coeff i := by
      exact_mod_cast step i (List.mem_range.mpr hi)
    have sc : 3 * ‖t‖ ≤ 1 / 4096 := by linarith [ht.trans (eps_small s)]
    simp only [f,norm_mul,Complex.norm_natCast,norm_pow,pow_succ]
    calc
      _ = (x.coeff (i+1):ℝ) * (3 * ‖t‖) * ‖t‖^i := by ring
      _ ≤ 4096*x.coeff i * (1/4096) * ‖t‖^i := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h sc (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have b := head_dominates x.i f cmp
  have pos : 0 < ‖f 0‖ := by
    simp only [f,pow_zero,mul_one,Complex.norm_natCast]
    exact_mod_cast h0
  intro h
  change ∑ i ∈ range (x.i+1), f i = 0 at h
  rw [h,zero_sub,norm_neg] at b
  linarith only [b,pos,norm_nonneg (f x.i)]

variable {K L : Type*} [CommRing K] [CommRing L]

theorem map_evaluate (x : Slot) (g : K →+* L) (f : ℕ → ℕ) (t : K) :
    g (x.evaluate f t) = x.evaluate f (g t) := by
  simp [evaluate]

theorem map_direct (x : Slot) (g : K →+* L) (t : K) :
    g (x.direct t) = x.direct (g t) :=
  x.map_evaluate g _ t

theorem map_reversed (x : Slot) (g : K →+* L) (t : K) :
    g (x.reversed t) = x.reversed (g t) :=
  x.map_evaluate g _ t

theorem marked (hx : x ∈ s.slots) {t : K} (g : K →+* ℂ) (ht : ‖g t‖ ≤ (eps s:ℝ)) :
    x.direct t ≠ 0 := by
  intro h
  apply direct_ne_zero hx ht
  rw [← map_direct,h,map_zero]

#print axioms marked
end Slot
end ErdosWoods.Comparison.Four.Spectral
