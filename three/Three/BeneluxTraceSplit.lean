import Three.BeneluxTraceRamified

/-!
# Square factors at a ramified stride

At odd index d=2k+1 the factors U(k+1)−U(k) and U(k+1)+U(k) are coprime.
The difference is 1 modulo z, while the sum is ±1 modulo z+4.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem U.sum_residue (z : ℤ) (k : ℕ) :
    z+4 ∣ (U z (k+1)+U z k)^2-1 := by
  have e := U.pell z k
  refine ⟨U z k*U z (k+1),?_⟩
  linear_combination e

theorem U.cross (z : ℤ) (ev : 2∣z) (k : ℕ) :
    (U z (k+1)-U z k).natAbs.Coprime (U z (k+1)+U z k).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp df dg
  have a := Int.natCast_dvd.mpr df
  have b := Int.natCast_dvd.mpr dg
  have ep : ¬(p:ℤ)∣2 := by
    intro h
    have one := ((h.trans ev).trans (U.residue z k))
    have f : (p:ℤ)∣1 := by simpa using dvd_sub a one
    exact hp.not_dvd_one (by exact_mod_cast f)
  have q := Nat.prime_iff_prime_int.mp hp
  apply apart_U z k p hp
  · apply (q.dvd_mul.mp (show (p:ℤ)∣2*U z k by
      convert dvd_sub b a using 1;ring)).resolve_left ep
  · apply (q.dvd_mul.mp (show (p:ℤ)∣2*U z (k+1) by
      convert dvd_add b a using 1;ring)).resolve_left ep

theorem U.split {z : ℤ} (pos : 0<z) (ev : 2∣z) {k : ℕ}
    (cl : IsSquare ((2*k+1)*(U z (2*k+1)).toNat)) :
    ((∀ p : ℕ, p.Prime → p∣2*k+1 → (p:ℤ)∣z) → ∃ a : ℤ, U z (k+1)-U z k=a^2) ∧
    ((∀ p : ℕ, p.Prime → p∣2*k+1 → (p:ℤ)∣z+4) → ∃ a : ℤ, U z (k+1)+U z k=a^2) := by
  obtain ⟨w,hw⟩ := cl
  have h : (U z (k+1)-U z k).natAbs * (U z (k+1)+U z k).natAbs * (2*k+1)=w^2 := by
    rw [←Int.natAbs_mul,mul_comm (U z (k+1)-U z k),←sq_sub_sq,←(U.doubling z k).2,mul_comm,sq,←hw]
    have e : (U z (2*k+1)).natAbs=(U z (2*k+1)).toNat := by
      have := U.cast z pos (2*k+1)
      omega
    rw [e]
  have a := U.cast z pos (k+1)
  have b := U.cast z pos k
  have g := U.growth (z:=z) (by omega) k
  have aux {x y : ℤ} (hx : 0≤x) (cp : x.natAbs.Coprime y.natAbs)
      (prod : x.natAbs*y.natAbs*(2*k+1)=w^2)
      (co : x.natAbs.Coprime (2*k+1)) : ∃ r : ℤ, x=r^2 := by
    rw [mul_assoc] at prod
    obtain ⟨r,e⟩ := exists_eq_pow_of_mul_eq_pow
      (Nat.isUnit_iff.mpr (cp.mul_right co).gcd_eq_one) prod
    refine ⟨r,?_⟩
    rw [←abs_of_nonneg hx,←Int.natCast_natAbs,e]
    simp
  constructor
  · intro side
    apply aux (by omega) (U.cross z ev k) h
    apply Nat.coprime_of_dvd
    intro p hp d l
    have u := (side p hp l).trans (U.residue z k)
    have one : (p:ℤ)∣1 := by simpa using dvd_sub (Int.natCast_dvd.mpr d) u
    exact hp.not_dvd_one (by exact_mod_cast one)
  · intro side
    rw [mul_comm (U z (k+1)-U z k).natAbs] at h
    apply aux (by omega) (U.cross z ev k).symm h
    apply Nat.coprime_of_dvd
    intro p hp d l
    have u := (side p hp l).trans (U.sum_residue z k)
    have one : (p:ℤ)∣1 := by
      simpa using dvd_sub (dvd_pow (Int.natCast_dvd.mpr d) (by decide : 2≠0)) u
    exact hp.not_dvd_one (by exact_mod_cast one)

theorem U.prime_split {z : ℤ} (pos : 0<z) (ev : 8∣z) {k : ℕ} (hp : (2*k+1).Prime)
    (cl : IsSquare ((2*k+1)*(U z (2*k+1)).toNat)) :
    ((↑(2*k+1:ℕ):ℤ) ∣ z ∧ ∃ a : ℤ, U z (k+1)-U z k=a^2) ∨
    ((↑(2*k+1:ℕ):ℤ) ∣ z+4 ∧ (2*k+1)%8=1 ∧ ∃ a : ℤ, U z (k+1)+U z k=a^2) := by
  have f := U.split pos (by omega) cl
  rcases U.ramified hp pos cl with l|r
  · exact Or.inl ⟨l,f.1 (fun p pr d => (Nat.prime_dvd_prime_iff_eq pr hp).mp d ▸ l)⟩
  have s := f.2 (fun p pr d => (Nat.prime_dvd_prime_iff_eq pr hp).mp d ▸ r)
  refine Or.inr ⟨r,?_,s⟩
  obtain ⟨a,ha⟩ := s
  have g := ((U.at_parameter z (k+1)).add (U.at_parameter z k)).of_dvd ev
  rw [ha,Int.ModEq] at g
  have m : a≡1 [ZMOD 8] ∨ a≡3 [ZMOD 8] ∨ a≡5 [ZMOD 8] ∨ a≡7 [ZMOD 8] := by
    simp only [Int.ModEq]
    have e : a%2=1 := by
      by_contra! h
      have t := pow_dvd_pow_of_dvd (show (2:ℤ)∣a by omega) 2
      omega
    omega
  rcases m with m|m|m|m <;>
    have h := Int.ModEq.pow 2 m <;>
    rw [Int.ModEq] at h <;> omega

#print axioms U.prime_split
end ErdosWoods.Three.Benelux.Vieta
