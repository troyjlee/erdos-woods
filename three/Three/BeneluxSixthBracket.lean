import Three.BeneluxSixthShort

/-! # The two possible square roots for a small error term -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private theorem neighbors {D a z k : ℤ} (ap : 0<a) (zp : 0≤z)
    (sm : 8*|k|<a) (low : a^2≤D) (eq : z^2=D-8*k) :
    let m : ℤ := D.toNat.sqrt
    z=m ∨ z=m+1 := by
  let m : ℤ := D.toNat.sqrt
  have dp : 0≤D := (sq_nonneg a).trans low
  have l : m^2≤D := by
    have p := Nat.sqrt_le D.toNat
    zify at p
    rw [Int.toNat_of_nonneg dp] at p
    simpa only [m,sq] using p
  have u : D<(m+1)^2 := by
    have p := Nat.lt_succ_sqrt D.toNat
    zify at p
    rw [Int.toNat_of_nonneg dp] at p
    simpa only [m,sq] using p
  have am : a≤m := by
    by_contra! b
    exact u.not_ge ((pow_le_pow_left₀ (by unfold m;positivity : 0≤m+1)
      (show m+1≤a by omega) 2).trans low)
  have w : m≤z := by
    by_contra! bad
    linarith only [sm,l,eq,am,ap,le_abs_self k,pow_le_pow_left₀ zp
      (show z≤m-1 by omega) 2]
  have x : z≤m+1 := by
    by_contra! bad
    linarith only [sm,u,eq,am,ap,neg_le_abs k,pow_le_pow_left₀
      (by omega : 0≤m+2) (show m+2≤z by omega) 2]
  change z=m ∨ z=m+1
  omega

theorem bracket_excludes {A z k : ℤ} (ap : 129≤A) (al : A<16385) (res : A%8=1)
    (zp : 0≤z) (sm : 8*|k|<A^6) (dvd : k∣A^12)
    (eq : z^2=A^12+16*A^11-8*k) : False := by
  have pa : 0<A := by omega
  have low : (A^6)^2≤A^12+16*A^11 := by
    rw [←pow_mul]
    exact le_add_of_nonneg_right (by positivity)
  have zz := neighbors (by positivity) zp sm low eq
  let a := A.toNat
  have ca : (a:ℤ)=A := Int.toNat_of_nonneg pa.le
  have h := block_at (i:=(a-129)/8) (by omega) (by omega) bracket_checked
  simp only [bracket,show 129+8*((a-129)/8)=a by omega,Bool.and_eq_true] at h
  let r := (a^12+16*a^11).sqrt
  have co : (A^12+16*A^11).toNat.sqrt=r := by
    rw [←ca]
    have p : (a:ℤ)^12+16*a^11=↑(a^12+16*a^11:ℕ) := by push_cast;rfl
    rw [p,Int.toNat_natCast]
  rw [co] at zz
  have stop (v : ℕ) (ev : z=v) (ok : direct a v=true) : False := by
    have d : A^12+16*A^11-z^2∣8*A^12 := by
      rw [eq,sub_sub_cancel]
      exact mul_dvd_mul_left _ dvd
    unfold direct at ok
    rw [ca,←ev,Int.emod_eq_zero_of_dvd d] at ok
    contradiction
  rcases zz with t|t
  · exact stop r t h.1
  exact stop (r+1) (by push_cast;exact t) h.2

#print axioms bracket_excludes
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
