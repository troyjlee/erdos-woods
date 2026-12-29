import Three.BeneluxVietaDescent
import Three.BeneluxVietaPrimes

/-!
# Divisibility on the signed conic

The two prime-support inclusions force u to divide u+v−uv.
The orbit descent handles the unbounded parameter ranges. The cases
z = 0 and z = −4 are degenerate, and for −3 ≤ z ≤ −1 the two
coordinates both lie in the interval [−12,−1].
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem odd_first {z u v : ℤ} (h : Law z u v) (hz : 3 ≤ (z+2).natAbs)
    (hu : u ≠ 0) (hv : v < 0) (cv : Covers u (N u v)) (c : Covers (v-1) (u-1))
    {n : ℕ} (eu : u = orbit z (2*n+1)) (ev : v = orbit z (2*n+2)) :
    u ∣ N u v := by
  subst u v
  have cs := (cover_odd (z:=z) (n:=n)).1 cv
  have short := U.short hz cs
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
  · exact False.elim (hu (by simp [orbit]))
  · rw [norm_odd,(orbit_odd z 1).1]
    simp only [U.eq_2,mul_one,neg_mul,neg_dvd]
    exact mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide))
  · have cj : Covers (z+2) z := by simpa [U] using cs
    exfalso
    apply no_forward h hz hv c cj
    · rw [(orbit_odd z 2).1]; simp only [U]; ring
    · rw [(orbit_odd z 2).2]; simp only [U]; ring

private theorem odd_second {z u v : ℤ} (h : Law z u v) (hz : 3 ≤ (z+2).natAbs)
    (hv : v < 0) (cv : Covers u (N u v)) (c : Covers (v-1) (u-1))
    {n : ℕ} (ev : v = orbit z (2*n+1)) (eu : u = orbit z (2*n+2)) : False := by
  subst u v
  have cs := (cover_odd (z:=z) (n:=n)).2 cv
  have short := U.short hz cs
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · simp [orbit] at hv
  · have cj : Covers (z+2) z := by simpa [U] using cs
    apply no_backward h hz hv c cj
    · rw [(orbit_odd z 1).2]; simp [U]
    · rw [(orbit_odd z 1).1]; simp [U]

private theorem large {z u v : ℤ} (h : Law z u v)
    (hz : 0 < z ∨ z ≤ -5 ∧ u ≤ 0 ∧ v ≤ 0)
    (hu : u ≠ 0) (hv : v < 0) (cv : Covers u (N u v)) (c : Covers (v-1) (u-1)) :
    u ∣ N u v := by
  have big : 3 ≤ (z+2).natAbs := by omega
  rcases descend h (by omega) with r|⟨n,eu,ev⟩|⟨n,ev,eu⟩
  · exact r.divides cv
  · rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm; subst n u v
      exact (divide_even (z:=z) (n:=m)).1 cv
    · subst n
      exact odd_first h big hu hv cv c eu ev
  · rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm; subst n u v
      exact (divide_even (z:=z) (n:=m)).2 cv
    · subst n
      exact False.elim (odd_second h big hv cv c ev eu)

private theorem exceptional {u v : ℤ} (h : Law (-4) u v)
    (hv : v < 0) (c : Covers (v-1) (u-1)) : False := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show (v-1).natAbs ≠ 1 by omega)
  have d := Int.natCast_dvd.mpr dp
  have eq := h.at_prime c hp d
  have hit : p ∣ 2^3 := Int.natCast_dvd_natCast.mp eq.dvd
  have pt : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hit)
  subst p
  have e : (u-v)^2 = 4*(-u-v) := by
    unfold Law N at h
    linear_combination h
  have dvd : (2:ℤ) ∣ u-v := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (by rw [e]; exact dvd_mul_right _ _)
  obtain ⟨m,hm⟩ := dvd
  rw [hm] at e
  have md := Int.sq_emod_four m
  have H : m^2 = -u-v := by linarith
  omega

private theorem small {z u v : ℤ} (h : Law z u v)
    (hu : u < 0) (hv : v < 0) (hz : -3 ≤ z) (cv : Covers u (N u v)) :
    u ∣ N u v := by
  have hn : N u v < 0 := by unfold N; nlinarith [mul_pos_of_neg_of_neg hu hv]
  have le : (u+v)^2 ≤ -3*N u v :=
    (show (u+v)^2 = z*N u v from h).trans_le (mul_le_mul_of_nonpos_right hz hn.le)
  have lb : -12 ≤ u+v := by
    unfold N at le
    nlinarith [sq_nonneg (u-v)]
  have test : ∀ i j : Fin 13, let a := -(i.val:ℤ); let b := -(j.val:ℤ)
      a < 0 → b < 0 → (a+b)^2 ≤ -3*N a b → N a b ∣ (a+b)^2 →
      ((2:ℤ) ∣ a → (2:ℤ) ∣ N a b) → a ∣ N a b := by unfold N; decide +kernel
  have check := test ⟨(-u).toNat,by omega⟩ ⟨(-v).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ -u),Int.toNat_of_nonneg (by omega : 0 ≤ -v),
    neg_neg] at check
  exact check hu hv le (by rw [show (u+v)^2 = z*N u v from h]; exact dvd_mul_left _ _)
    (cv 2 Nat.prime_two)

/-- The signed conic and the two support inclusions force divisibility. -/
theorem force {z u v : ℤ} (h : Law z u v) (hu : u ≠ 0) (hv : v < 0)
    (cv : Covers u (N u v)) (c : Covers (v-1) (u-1)) : u ∣ N u v := by
  rcases lt_trichotomy 0 z with pos|eq|neg
  · exact large h (.inl pos) hu hv cv c
  · subst z
    have sum : u+v = 0 := by unfold Law at h; nlinarith
    rw [N,sum,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · have un : u < 0 := by
      by_contra! ge
      have hn : 0 < N u v := by
        unfold N
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hv.le (by omega : 0 ≤ u-1)]
      unfold Law at h
      exact (mul_neg_of_neg_of_pos neg hn).not_ge (h ▸ sq_nonneg _)
    rcases (show z ≤ -5 ∨ z = -4 ∨ -3 ≤ z by omega) with lo|rfl|hi
    · exact large h (.inr ⟨lo,un.le,hv.le⟩) hu hv cv c
    · exact False.elim (exceptional h hv c)
    · exact small h un hv hi cv

#print axioms force
end ErdosWoods.Three.Benelux.Vieta
