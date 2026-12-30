import Three.BeneluxOrbitShift
import Three.BeneluxEightZero

/-!
# Coprime half-traces on the even-parameter orbit

When z=2t, T(m) is half the trace. For m>0, if T(m) is odd,
the factor T(m) in U(2m)=2U(m)T(m) splits off coprimely even after
multiplication by 2^k z.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

def halfTrace (t : ℤ) (m : ℕ) : ℤ := U (2*t) (m+1) - (t+1)*U (2*t) m

theorem half_pell (t : ℤ) (m : ℕ) :
    halfTrace t m ^ 2 - t*(t+2)*U (2*t) m ^ 2 = 1 := by
  unfold halfTrace
  linear_combination U.pell (2*t) m

theorem half_double (t : ℤ) (m : ℕ) :
    halfTrace t (2*m) = 2*halfTrace t m ^ 2-1 := by
  have aux (k : ℕ) : traceU (2*t) k = 2*halfTrace t k := by
    unfold traceU halfTrace; ring
  have d := trace_double (2*t) m
  rw [aux,aux] at d
  linarith only [d]

theorem half_step (t : ℤ) (m : ℕ) :
    U (2*t) (2*m) = 2*U (2*t) m*halfTrace t m := by
  rw [(U.doubling _ _).1];unfold halfTrace;ring

theorem half_positive {t : ℤ} (ht : 0<t) (m : ℕ) :
    0 ≤ U (2*t) m ∧ 0 < halfTrace t m := by
  induction m with
  | zero => simp [U,halfTrace]
  | succ m ih =>
    unfold halfTrace at *
    rw [U.eq_3 (2*t) m]
    have w : 0 ≤ U (2*t) (m+1) := by nlinarith [mul_nonneg ht.le ih.1]
    exact ⟨w,by nlinarith [mul_nonneg ht.le ih.1,mul_nonneg ht.le w]⟩

private theorem half_coprime {t : ℤ} {m : ℕ} (odd : halfTrace t m%2=1) (k : ℕ) :
    (halfTrace t m).natAbs.Coprime ((2^k*(2*t))*U (2*t) m).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp da db
  have a := Int.natCast_dvd.mpr da
  have b := Int.natCast_dvd.mpr db
  have pr := Nat.prime_iff_prime_int.mp hp
  have no : ¬ (p:ℤ) ∣ 2 := by
    intro d
    have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast d)
    subst p
    norm_num at a;omega
  have hit : (p:ℤ) ∣ t*(t+2)*U (2*t) m ^ 2 := by
    rcases pr.dvd_mul.mp b with left|right
    · have d := (pr.dvd_mul.mp left).resolve_left (fun h => no (pr.dvd_of_dvd_pow h))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((pr.dvd_mul.mp d).resolve_left no) _) _
    exact dvd_mul_of_dvd_right (dvd_pow right (by decide)) _
  have one := dvd_sub (dvd_pow a (by decide : 2≠0)) hit
  rw [half_pell] at one
  exact hp.not_dvd_one (by exact_mod_cast one)

theorem split_half {t X : ℤ} {m k : ℕ} (ht : 0<t)
    (odd : halfTrace t m%2=1)
    (eq : (2^k*(2*t))*U (2*t) (2*m) = X^2) :
    (∃ a : ℤ, halfTrace t m = a^2) ∧
    (∃ b : ℤ, (2^(k+1)*(2*t))*U (2*t) m = b^2) := by
  have cp := half_coprime odd (k+1)
  have e : halfTrace t m * ((2^(k+1)*(2*t))*U (2*t) m) = X^2 := by
    rw [half_step] at eq
    rw [pow_succ]
    linarith only [eq]
  have aux {a b : ℤ} (c : a.natAbs.Coprime b.natAbs)
      (f : a*b=X^2) (pos : 0 ≤ a) : ∃ z : ℤ, a=z^2 := by
    have id := congrArg Int.natAbs f
    rw [Int.natAbs_mul, Int.natAbs_pow] at id
    obtain ⟨u,h⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr c.gcd_eq_one) id
    refine ⟨u,?_⟩
    have r : (a.natAbs:ℤ) = (u:ℤ)^2 := by exact_mod_cast h
    rwa [Int.natCast_natAbs,abs_of_nonneg pos] at r
  exact ⟨aux cp e (half_positive ht m).2.le, aux cp.symm ((mul_comm _ _).trans e)
    (mul_nonneg (by positivity) (half_positive ht m).1)⟩

end ErdosWoods.Three.Benelux.Vieta
