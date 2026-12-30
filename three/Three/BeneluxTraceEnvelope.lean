import Three.BeneluxTraceBinomial
import Three.BeneluxTraceLength

/-!
# Exponential envelope for the trace parameter

The index m supplies an approximation on each factor congruent to
1 modulo 4, or on each large odd factor if m is even. At an odd
index, the other square supplies an approximation at 2m−1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride
open ErdosWoods.Three.Benelux.Vieta.Taylor

def envelope (k : ℕ) : ℕ := 5*(k/4+1)*4^(k/4)

theorem envelope_mono : Monotone envelope := by
  intro i j h
  unfold envelope
  gcongr

variable {z m : ℕ} (st : Stride z m)

include st

theorem exp_stride {k r : ℕ} (de : m=r*k) (co : k%4=1) (big : 1<k) :
    z^r < envelope k := by
  let d := k/4
  have e : k=2*(2*d)+1 := by dsimp [d];omega
  have rp : 0<r := by
    by_contra! h
    rw [show r=0 by omega,zero_mul] at de
    exact st.mp.ne' de
  rw [e] at de
  obtain ⟨u,h⟩ := st.all_minus de
  by_contra! cost
  exact no_simple_pow (a:=1) (y:=u) st.toIndexTest.high (by have := st.ev;omega)
    (.inl rfl) (by omega : 0<d) rp (by simpa [envelope] using cost) (by simpa using h)

theorem exp_even {k r : ℕ} (de : m=2*r*k) (odd : Odd k) (big : 11≤k) :
    z^r < envelope k := by
  have rp : 0<r := by
    by_contra! h
    rw [show r=0 by omega,mul_zero,zero_mul] at de
    exact st.mp.ne' de
  by_cases co : k%4=1
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by have := st.high;omega : 0<z)
      (by omega : r≤2*r)) (st.exp_stride de co (by omega))
  let d := k/4
  have e : k=2*(2*d+1)+1 := by have := Nat.odd_iff.mp odd;dsimp [d];omega
  rw [e] at de
  obtain ⟨u,h⟩ := st.all_minus de
  rw [trace_double,show traceU z r^2-2-2=traceU z r^2-4 by omega] at h
  by_contra! cost
  exact no_double_pow (a:=1) (y:=u) st.toIndexTest.high (by have := st.ev;omega)
    (.inl rfl) (by omega : 2≤d) rp (by simpa [envelope] using cost) (by simpa using h)

omit st in
theorem exp_parameter {b : ℤ} {n : ℕ} (st : Stride z (n+1)) (big : 4≤n)
    (eight : ¬8∣n+1) (sq : U z (n+1)-U z n = b^2) :
    z < envelope (if 2∣n+1 then (n+1)/2 else if 4∣n then n+1 else 2*n+1) := by
  split
  · rename_i even
    obtain ⟨p,g,hp,_,e⟩ := st.even_shape (by omega) eight even
    obtain ⟨r,rp,f⟩ : ∃ r : ℕ, 1≤r ∧ n+1=2*r*p := by
      rcases e with u|u
      · exact ⟨1, by omega, by omega⟩
      exact ⟨2, by omega, by omega⟩
    have l := st.exp_even f (hp.odd_of_ne_two (by omega)) (by omega)
    have e1 := Nat.pow_le_pow_right (by have := st.high;omega : 0<z) rp
    rw [pow_one] at e1
    exact lt_of_lt_of_le (lt_of_le_of_lt e1 l) (envelope_mono (by omega))
  · rename_i odd
    split
    · have r := st.exp_stride (k:=n+1) (r:=1) (by simp) (by omega) (by omega)
      simpa using r
    let d := n/2
    have de : n=2*d := by dsimp [d];omega
    have one : traceU z 1 - 2=(z:ℤ) := by unfold traceU;norm_num [U];ring
    by_contra! cost
    apply no_simple_pow (d:=d) (r:=1) (a:=1) (y:=b) st.toIndexTest.high
      (by have := st.ev;omega) (.inl rfl) (by omega) (by decide)
    · simpa [envelope,show (2*n+1)/4=d by omega] using cost
    rw [one,←de,one_mul]
    exact sq

#print axioms exp_parameter
end ErdosWoods.Three.Benelux.Vieta.Stride
