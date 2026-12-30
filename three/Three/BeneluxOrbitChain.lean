import Three.BeneluxOrbitEven

/-!
# Consecutive square traces

If the index has exactly j factors of two, the even-parameter equation
forces j successive squares along a doubling orbit. The first square is
−1 modulo (z+4)/2. Two successive squares give the quartic equation
b²+1=2a⁴.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem trace_chain {t : ℤ} (ht : 0<t) (et : 2∣t) (r j k : ℕ) {X : ℤ}
    (eq : (2^k*(2*t))*U (2*t) (2^j*r) = X^2) :
    (∃ a : ℤ, (2^(k+j)*(2*t))*U (2*t) r = a^2) ∧
    ∀ i : ℕ, i<j → ∃ a : ℤ, halfTrace t (2^i*r) = a^2 := by
  induction j generalizing X k with
  | zero => exact ⟨⟨X,by simpa using eq⟩,fun i h => False.elim (by omega)⟩
  | succ j ih =>
    rw [pow_succ' (2:ℕ),mul_assoc (2:ℕ) _ r] at eq
    have odd : halfTrace t (2^j*r)%2=1 := by
      have dv : (2:ℤ) ∣ 2*t*(t+2) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      rcases Nat.even_or_odd (2^j*r) with e|o
      · exact (half_even_mod t (even_iff_two_dvd.mp e)).of_dvd dv
      have h := (half_odd_mod t o).of_dvd dv
      rw [Int.ModEq] at h;omega
    obtain ⟨high,⟨Y,step⟩⟩ := split_half ht odd eq
    obtain ⟨low,prev⟩ := ih _ step
    refine ⟨by rwa [show k+j.succ=k+1+j by omega],?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|e
    · exact prev i h
    exact e.symm ▸ high

theorem orbit_chain {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) {r j : ℕ} (idx : n+1=2^j*r) :
    (∃ a : ℤ, (2^j*z)*U z r = a^2) ∧
    ∀ i : ℕ, i<j → ∃ a : ℤ, halfTrace (z/2) (2^i*r) = a^2 := by
  have high := (even_trace pos even dx eq sq).1
  obtain ⟨t,rfl⟩ := even
  have bp : b^2 ≠ 0 := by
    have res := U.residue (2*t) n
    rw [sq] at res
    intro h
    rw [h] at res
    exact (by decide : ¬(2:ℤ)∣0-1) ((dvd_mul_right (2:ℤ) t).trans res)
  rw [sq] at eq
  have db := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show b^2 ∣ X^2 by rw [eq];exact dvd_mul_left _ _)
  obtain ⟨c,dc⟩ := db
  have e : (2^0*(2*t))*U (2*t) (2^j*r)=c^2 := by
    rw [dc,mul_pow] at eq
    apply mul_right_cancel₀ bp
    rw [pow_zero,one_mul,←idx,←eq,mul_comm (b^2)]
  rw [show 2*t/2=t by omega]
  simpa only [zero_add] using trace_chain (by omega : 0<t) (by omega) r j 0 e

theorem trace_minus_one {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) (en : 2∣n+1) :
    ∃ a : ℤ, a^2 ≡ -1 [ZMOD z/2+2] := by
  obtain ⟨j,r,odd,idx⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
  have jp : 0<j := by
    have := Nat.odd_iff.mp odd
    by_contra! h
    rw [show j=0 by omega,pow_zero,one_mul] at idx
    omega
  obtain ⟨a,ha⟩ := (orbit_chain pos even dx eq sq idx).2 _ jp
  rw [pow_zero,one_mul] at ha
  refine ⟨a,?_⟩
  rw [←ha]
  refine ((half_odd_mod (z/2) odd).of_dvd (dvd_mul_left _ _)).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-1,by ring⟩

/-- An index divisible by four forces a solution of the quartic
2a⁴ = b²+1 beyond both a²=1 and a²=169. -/
theorem orbit_quartic {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) (en : 4∣n+1) :
    ∃ a c : ℤ, 2*a^4=c^2+1 ∧ a^2≠1 ∧ a^2≠169 := by
  have dz := (even_trace pos even dx eq sq).1
  obtain ⟨t,rfl⟩ := even
  obtain ⟨r,idx⟩ := en
  have p : 0<r := by omega
  have h := orbit_chain pos (dvd_mul_right _ _) dx eq sq (j:=2) idx
  rw [show 2*t/2=t by omega] at h
  obtain ⟨u,hu⟩ := h.1
  obtain ⟨a,ha⟩ := h.2 0 (by decide)
  obtain ⟨c,hc⟩ := h.2 1 (by decide)
  rw [pow_zero,one_mul] at ha
  rw [pow_one,half_double,ha] at hc
  have pell := half_pell t r
  rw [ha] at pell
  have up : 0 < U (2*t) r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    obtain ⟨pr,f⟩ := half_positive (show 0<t by omega) r
    unfold halfTrace at f
    nlinarith [mul_nonneg (show 0≤t by omega) pr]
  refine ⟨a,c,by linarith only [hc],?_,?_⟩
  · intro e
    have hi : 0 < t*(t+2)*U (2*t) r^2 := by
      have : 0<t := by omega
      positivity
    rw [e] at pell
    linarith
  intro e
  rw [e] at pell
  have q : (t+2)*(u^2)^2=1827840*t := by
    linear_combination -64*t*pell - (t+2)*(2^2*(2*t)*U (2*t) r+u^2)*hu
  have l : 34^2 < u^2 := by
    by_contra! le
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg u) le 2)
      (show 0 ≤ t+2 by omega)
    linarith [show 8≤t by omega]
  have v : u^2 < 37^2 := by
    by_contra! ge
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ge 2)
      (show 0 ≤ t+2 by omega)
    linarith
  have dd : 64∣u^2 := by
    rw [←hu]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (2^2 : ℤ)) dz) _
  have small : -37 < u ∧ u < 37 := by constructor <;> nlinarith
  have big : u < -34 ∨ 34 < u := by by_contra! h; nlinarith [h.1,h.2]
  rcases (show u = -36 ∨ u = -35 ∨ u = 35 ∨ u = 36 by omega) with h|h|h|h <;> norm_num [h] at dd

#print axioms trace_minus_one
#print axioms orbit_quartic
end ErdosWoods.Three.Benelux.Vieta
