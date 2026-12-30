import Three.BeneluxVietaOrbit

/-!
# A sign change on a dyadic step of the zero orbit

The trace at index m is L(m)=2U(m+1)−(z+2)U(m). Modulo this trace,
shifting the index by 2m changes the sign. For m a positive even
power of two and z odd, the trace is 7 modulo 8 and −1 modulo z+1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

def traceU (z : ℤ) (m : ℕ) : ℤ := 2*U z (m+1)-(z+2)*U z m

theorem trace_double (z : ℤ) (m : ℕ) : traceU z (2*m) = traceU z m ^ 2 - 2 := by
  unfold traceU
  rw [(U.doubling z m).1,(U.doubling z m).2]
  linear_combination -2 * U.pell z m

theorem trace_shift (z : ℤ) (m n : ℕ) :
    U z (2*m+n) ≡ -U z n [ZMOD traceU z m] ∧
    U z (2*m+n+1) ≡ -U z (n+1) [ZMOD traceU z m] := by
  induction n with
  | zero =>
    simp only [add_zero,zero_add,U.eq_1,U.eq_2,neg_zero]
    constructor
    · rw [(U.doubling z m).1,Int.modEq_zero_iff_dvd]
      exact dvd_mul_left _ _
    rw [(U.doubling z m).2,Int.modEq_iff_dvd]
    refine ⟨-U z (m+1),?_⟩
    unfold traceU
    linear_combination U.pell z m
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show 2*m+n.succ+1=2*m+n+2 by omega, U.eq_3, U.eq_3 z n,
      show -((z+2)*U z (n+1)-U z n)=(z+2)*(-U z (n+1))-(-U z n) by ring]
    exact (ih.2.mul_left _).sub ih.1

theorem trace_odd_shift (z : ℤ) (m k : ℕ) :
    U z (2*m*(2*k+1)) ≡ 0 [ZMOD traceU z m] ∧
    U z (2*m*(2*k+1)+1) ≡ -1 [ZMOD traceU z m] := by
  induction k with
  | zero => simpa [U.eq_1,U.eq_2] using trace_shift z m 0
  | succ k ih =>
    rw [show 2*m*(2*k.succ+1)=2*m+(2*m+2*m*(2*k+1)) by rw [Nat.succ_eq_add_one];ring]
    have u := trace_shift z m (2*m*(2*k+1))
    have v := trace_shift z m (2*m+2*m*(2*k+1))
    exact ⟨(v.1.trans (by simpa only [neg_neg] using u.1.neg)).trans ih.1,
      (v.2.trans (by simpa only [neg_neg] using u.2.neg)).trans ih.2⟩

private theorem odd_square {a : ℤ} (ha : a%2=1) : a^2 ≡ 1 [ZMOD 8] := by
  have h : a≡1 [ZMOD 8] ∨ a≡3 [ZMOD 8] ∨ a≡5 [ZMOD 8] ∨ a≡7 [ZMOD 8] := by
    simp only [Int.ModEq];omega
  rcases h with h|h|h|h <;> exact (h.pow 2).trans (by decide)

theorem trace_dyadic {z : ℤ} (pos : 0 < z) (odd : z%2=1) (k : ℕ) :
    3 ≤ traceU z (2*2^k) ∧ traceU z (2*2^k)%8=7 ∧
    traceU z (2*2^k) ≡ -1 [ZMOD z+1] := by
  induction k with
  | zero =>
    rw [pow_zero,trace_double,show traceU z 1=z+2 by simp [traceU,U];ring]
    have sq := odd_square (show (z+2)%2=1 by omega)
    rw [Int.ModEq] at sq
    refine ⟨by nlinarith,by omega,?_⟩
    rw [Int.modEq_iff_dvd];exact ⟨-(z+3),by ring⟩
  | succ k ih =>
    rw [pow_succ',trace_double]
    have sq := odd_square (show traceU z (2*2^k)%2=1 by omega)
    rw [Int.ModEq] at sq
    refine ⟨by nlinarith [ih.1],by omega,?_⟩
    exact ((ih.2.2.pow 2).sub_right 2).trans (by norm_num)

theorem trace_witness {z : ℤ} (pos : 0 < z) (odd : z%2=1)
    {n : ℕ} (pn : 0<n) (step : 4 ∣ n) :
    ∃ L : ℤ, 3 ≤ L ∧ L%8=7 ∧ L ≡ -1 [ZMOD z+1] ∧
      U z n ≡ 0 [ZMOD L] ∧ U z (n+1) ≡ -1 [ZMOD L] := by
  obtain ⟨a,rfl⟩ := step
  obtain ⟨k,_,⟨b,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  obtain ⟨p,h,c⟩ := trace_dyadic pos odd k
  rw [show 4*(2^k*(2*b+1))=2*(2*2^k)*(2*b+1) by ring]
  exact ⟨_,p,h,c,trace_odd_shift z _ _⟩

end ErdosWoods.Three.Benelux.Vieta
