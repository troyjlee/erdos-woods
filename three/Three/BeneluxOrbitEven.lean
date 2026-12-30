import Three.BeneluxOrbitHalf

/-!
# Dyadic restrictions from a square on the positive orbit

At an even index one may peel off factors of two until the trace is
taken at an odd index. For t even this half-trace is t+1 modulo 8.
For t odd the half-trace at twice an odd index is 7 modulo 8.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem half_odd_mod (t : ℤ) {n : ℕ} (odd : Odd n) :
    halfTrace t n ≡ t+1 [ZMOD 2*t*(t+2)] := by
  obtain ⟨a,rfl⟩ := odd
  induction a with
  | zero => rw [show halfTrace t (2*0+1)=t+1 by simp [halfTrace,U];ring]
  | succ a ih =>
    rw [show 2*a.succ+1=2*a+1+2 by omega]
    refine Int.ModEq.trans ?_ ih
    rw [Int.modEq_iff_dvd]
    refine ⟨-U (2*t) (2*a+1+1),?_⟩
    generalize 2*a+1=n
    unfold halfTrace
    rw [U.eq_3 (2*t) (n+1), U.eq_3 (2*t) n]
    ring

theorem half_even_mod (t : ℤ) {n : ℕ} (ev : 2∣n) :
    halfTrace t n ≡ 1 [ZMOD 2*t*(t+2)] := by
  obtain ⟨a,rfl⟩ := ev
  rw [half_double,Int.modEq_iff_dvd]
  refine ⟨-U (2*t) a ^ 2,?_⟩
  linear_combination -2 * half_pell t a

private theorem odd_sq {a : ℤ} (ha : a%2=1) : a^2 ≡ 1 [ZMOD 8] := by
  have h : a≡1 [ZMOD 8] ∨ a≡3 [ZMOD 8] ∨ a≡5 [ZMOD 8] ∨ a≡7 [ZMOD 8] := by
    simp only [Int.ModEq];omega
  rcases h with h|h|h|h <;> exact (h.pow 2).trans (by decide)

theorem even_index {t X : ℤ} {n k : ℕ} (ht : 0<t)
    (pn : 0<n) (en : 2∣n) (ok : 2∣t ∨ 4∣n)
    (eq : (2^k*(2*t))*U (2*t) n = X^2) : 8∣t := by
  obtain ⟨a,rfl⟩ := en
  by_cases e : 2∣a
  · have mo := (half_even_mod t e).of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _ : (2:ℤ) ∣ 2*t*(t+2))
    have od : halfTrace t a%2=1 := mo
    obtain ⟨⟨u,s⟩,⟨v,h⟩⟩ := split_half ht od eq
    by_cases cont : 2∣t ∨ 4∣a
    · exact even_index ht (by omega) e cont h
    obtain ⟨b,rfl⟩ := e
    have bo : Odd b := Nat.odd_iff.mpr (by omega)
    have b0 := (half_odd_mod t bo).of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _ : (2:ℤ) ∣ 2*t*(t+2))
    rw [Int.ModEq] at b0
    rw [half_double] at s
    have d := Int.sq_emod_four (halfTrace t b)
    have f := Int.sq_emod_four u
    have q : 4 ∣ halfTrace t b ^ 2 := by
      exact pow_dvd_pow_of_dvd (by omega : (2:ℤ) ∣ halfTrace t b) 2
    omega
  have et : 2∣t := by omega
  have cm : 8 ∣ 2*t*(t+2) := by
    convert mul_dvd_mul (mul_dvd_mul (dvd_refl (2:ℤ)) et) (show (2:ℤ)∣t+2 by omega) using 1
    norm_num
  have mo := (half_odd_mod t (Nat.odd_iff.mpr (by omega : a%2=1))).of_dvd cm
  rw [Int.ModEq] at mo
  obtain ⟨⟨u,s⟩,_⟩ := split_half ht (by omega) eq
  have uo : u%2=1 := by
    by_contra! h
    have d := dvd_pow (by omega : (2:ℤ) ∣ u) (by decide : 2 ≠ 0)
    omega
  have h := odd_sq uo
  rw [Int.ModEq] at h
  omega
termination_by n
decreasing_by omega

private theorem step_sign {z d : ℤ} (hd : d ∣ z+2) (n : ℕ) :
    U z (n+2) ≡ -U z n [ZMOD d] := by
  rw [U.eq_3,Int.modEq_iff_dvd]
  convert dvd_neg.mpr (dvd_mul_of_dvd_left hd (U z (n+1))) using 1
  ring

private theorem no_half_odd {t b : ℤ} (ht : ¬2∣t) (a : ℕ)
    (sq : U (2*t) (4*a+2) - U (2*t) (4*a+1) = b^2) : False := by
  have mod4 : 4 ∣ 2*t+2 := by omega
  have h : U (2*t) (4*a+2) ≡ 0 [ZMOD 4] ∧ U (2*t) (4*a+1) ≡ 1 [ZMOD 4] := by
    clear sq
    induction a with
    | zero => simp [U,Int.ModEq,Int.emod_eq_zero_of_dvd mod4]
    | succ a ih =>
      have step (n : ℕ) : U (2*t) (n+2+2) ≡ U (2*t) n [ZMOD 4] :=
        (step_sign mod4 _).trans (by simpa only [neg_neg] using (step_sign mod4 n).neg)
      rw [show 4*a.succ+2=4*a+2+2+2 by omega, show 4*a.succ+1=4*a+1+2+2 by omega]
      exact ⟨(step _).trans ih.1,(step _).trans ih.2⟩
  have e := h.1.sub h.2
  rw [sq,Int.ModEq] at e
  have d := Int.sq_emod_four b
  omega

private theorem odd_U (t : ℤ) (a : ℕ) : U (2*t) (2*a+1) % 2 = 1 := by
  induction a with
  | zero => simp [U]
  | succ a ih =>
    rw [show 2*a.succ+1=2*a+1+2 by omega]
    have h := step_sign (show (2:ℤ)∣2*t+2 by omega) (2*a+1)
    rw [Int.ModEq] at h
    omega

theorem even_trace {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) :
    16∣z ∧ (2∣n+1 ∨ 64∣z) := by
  obtain ⟨t,rfl⟩ := even
  have ht : 0<t := by omega
  rcases Nat.even_or_odd (n+1) with en|⟨a,ha⟩
  · have en := even_iff_two_dvd.mp en
    have ok : 2∣t ∨ 4∣n+1 := by
      by_contra! h
      have k : 4*(n/4)+1=n := by omega
      apply no_half_odd (b:=b) h.1 (n/4)
      rw [show 4*(n/4)+2=n+1 by omega,k]
      exact sq
    have bp : b^2 ≠ 0 := by
      have res := U.residue (2*t) n
      rw [sq] at res
      intro h
      rw [h] at res
      have e := dvd_mul_right (2:ℤ) t
      exact (by decide : ¬(2:ℤ)∣0-1) (e.trans res)
    rw [sq] at eq
    have db := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (show b^2 ∣ X^2 by rw [eq];exact dvd_mul_left _ _)
    obtain ⟨c,dc⟩ := db
    have e : (2^0*(2*t))*U (2*t) (n+1)=c^2 := by
      rw [dc,mul_pow] at eq
      apply mul_right_cancel₀ bp
      rw [pow_zero,one_mul,←eq,mul_comm (b^2)]
    have := even_index ht (by omega) en ok e
    exact ⟨by omega,.inl (by omega)⟩
  have h : (64:ℤ)∣X^2 := pow_dvd_pow_of_dvd dx 2
  rw [eq] at h
  have odd : U (2*t) (n+1)%2=1 := by rw [ha];exact odd_U t a
  have odd' : (U (2*t) (n+1)-U (2*t) n)%2=1 := by
    have res := (dvd_mul_right (2:ℤ) t).trans (U.residue (2*t) n)
    omega
  have cp {d : ℤ} (od : d%2=1) : IsCoprime (64:ℤ) d := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr
      (show d.natAbs%2=1 by omega))).symm.pow_left 6
  have dv := (cp odd).dvd_of_dvd_mul_right ((cp odd').dvd_of_dvd_mul_right h)
  exact ⟨by omega,.inr dv⟩

#print axioms even_trace
end ErdosWoods.Three.Benelux.Vieta
