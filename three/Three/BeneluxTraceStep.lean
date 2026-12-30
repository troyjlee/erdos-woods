import Three.BeneluxTraceDyadic

/-!
# Changing stride in the zero-orbit recurrence

For a stride k the new parameter is the trace at k minus two.
The characteristic discriminant acquires the square factor U(k)².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem U.stride (z : ℤ) (k n : ℕ) :
    U z (2*k+n)=traceU z k*U z (k+n)-U z n ∧
    U z (2*k+n+1)=traceU z k*U z (k+n+1)-U z (n+1) := by
  induction n with
  | zero =>
    simp only [add_zero,zero_add,U.eq_1,U.eq_2,(U.doubling z k).1,(U.doubling z k).2]
    unfold traceU
    constructor
    · ring
    · linear_combination -U.pell z k
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change U z (2*k+n+2)=traceU z k*U z (k+n+2)-U z (n+2)
    rw [U.eq_3,U.eq_3,U.eq_3,ih.1,ih.2]
    ring

theorem U.compose (z : ℤ) (k m : ℕ) :
    U z (k*m) = U z k * U (traceU z k-2) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more m a b =>
    rw [show k*(m+2)=2*k+k*m by ring,(U.stride z k (k*m)).1,
      show k+k*m=k*(m+1) by ring,a,b,U.eq_3 _ m]
    ring

theorem trace_triple (z : ℤ) (k : ℕ) :
    traceU z (3*k) = traceU z k^3-3*traceU z k := by
  have h := U.stride z k k
  rw [show 3*k=2*k+k by omega]
  unfold traceU
  rw [h.1,h.2,←two_mul]
  have d := trace_double z k
  unfold traceU at d ⊢
  linear_combination (2*U z (k+1)-(z+2)*U z k)*d

theorem trace_norm (z : ℤ) (k : ℕ) :
    (traceU z k-2)*(traceU z k-2+4) = z*(z+4)*(U z k)^2 := by
  unfold traceU
  linear_combination 4*U.pell z k

theorem trace_dvd (z : ℤ) (k : ℕ) : z ∣ traceU z k-2 := by
  convert dvd_sub (dvd_mul_of_dvd_right (U.residue z k) 2) (dvd_mul_right z (U z k)) using 1
  unfold traceU
  ring

theorem trace_grows {z : ℤ} (p : 0<z) (k : ℕ) (kp : 0<k) : z+2 ≤ traceU z k := by
  suffices ∀ m : ℕ, z+2 ≤ traceU z (m+1) ∧ 0≤U z (m+1) by
    simpa [Nat.sub_add_cancel kp] using (this (k-1)).1
  intro m
  induction m with
  | zero => simp [traceU,U];omega
  | succ m ih =>
    have b := U.cast z p (m+2)
    have c : 2≤traceU z (m+1) := by omega
    have a : 0<U z (m+2)-U z (m+1) := by
      unfold traceU at c
      linarith only [c,mul_nonneg p.le ih.2]
    refine ⟨?_,by change 0≤U z (m+2);omega⟩
    have h := ih.1
    unfold traceU at h ⊢
    change z+2≤2*U z (m+3)-(z+2)*U z (m+2)
    rw [U.eq_3 z (m+1)]
    linarith only [h,mul_nonneg p.le (show 0≤U z (m+2) by omega),mul_nonneg p.le ih.2]

theorem U.at_minus_four (z : ℤ) (m : ℕ) :
    U z (2*m) ≡ -(↑(2*m:ℕ):ℤ) [ZMOD z+4] ∧
    U z (2*m+1) ≡ ↑(2*m+1:ℕ) [ZMOD z+4] := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    have e : z+2 ≡ -2 [ZMOD z+4] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
    have a : U z (2*m+2) ≡ -(↑(2*(m+1):ℕ):ℤ) [ZMOD z+4] := by
      rw [U.eq_3]
      convert (e.mul ih.2).sub ih.1 using 1
      push_cast;ring
    rw [show 2*m.succ=2*m+2 by omega]
    refine ⟨a,?_⟩
    rw [show 2*m+2+1=2*m+1+2 by omega,U.eq_3 z (2*m+1)]
    convert (e.mul a).sub ih.2 using 1
    push_cast;ring

#print axioms U.compose
end ErdosWoods.Three.Benelux.Vieta
