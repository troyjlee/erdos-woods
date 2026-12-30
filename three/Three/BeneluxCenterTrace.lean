import Three.BeneluxCenterOrbit
import Three.BeneluxOrbitSign

/-!
# The square coordinate on the orbit from zero

Writing a and B for consecutive terms and F = B−a, the Pell
identity gives F² = 1+z a B. In particular F is coprime to z B.
If z B F is a square, both factors have to be squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem increasing {z : ℤ} (hz : 0<z) (n : ℕ) :
    0≤U z n ∧ U z n < U z (n+1) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    change 0≤U z (n+1) ∧ U z (n+1)<U z (n+2)
    rw [U.eq_3 z n]
    exact ⟨by omega,by linarith only [ih.2,mul_pos hz (show 0<U z (n+1) by omega)]⟩

theorem trace_squares {X n : ℕ} {z : ℤ} (hz : 0<z) (hn : 0<n)
    (e : (X:ℤ)^2=z*U z (n+1)*(U z (n+1)-U z n)) :
    2≤n ∧ z%2=0 ∧ ∃ R S B : ℕ, X=R*S ∧ R.Coprime S ∧ 1<R ∧ R<S ∧
      U z (n+1)-U z n=(R:ℤ)^2 ∧ U z (n+1)=B ∧ (S:ℤ)^2=z*B ∧
      R^2<B ∧ R^4=1+S^2*(B-R^2) := by
  have idx : 2≤n := by
    by_contra! sm
    rw [show n=1 by omega] at e
    simp only [U] at e
    apply nonsquare_three (X:=X) (z:=z.toNat) (by omega)
    zify
    rw [Int.toNat_of_nonneg hz.le]
    linarith only [e]
  let F := (U z (n+1)-U z n).toNat
  let B := (U z (n+1)).toNat
  let Z := z.toNat
  have inc := increasing hz n
  have a : 0<U z n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change 0 < U z (i+1)
    have := increasing hz i
    omega
  have f : U z (n+1)-U z n=F := by dsimp [F];omega
  have b : U z (n+1)=B := by dsimp [B];omega
  have zz : z=Z := by dsimp [Z];omega
  have zp : 0<Z := by omega
  have lt : F<B := by omega
  have eq : X^2=F*(Z*B) := by
    zify
    rw [←zz,←b,←f,mul_comm (U _ _ - _)]
    exact e
  have pell : F^2=1+Z*B*(B-F) := by
    zify [lt.le]
    rw [←zz,←b,←f]
    linarith only [U.pell z n]
  have co : F.Coprime (Z*B) := by
    apply Nat.coprime_of_dvd
    intro p hp pf pd
    apply hp.not_dvd_one
    have u : p∣F^2 := dvd_pow pf (by decide)
    rw [pell] at u
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left pd (B-F))).mpr u
  obtain ⟨R,r⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) eq.symm
  obtain ⟨S,s⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((mul_comm _ _).trans eq.symm)
  rw [r,s,←mul_pow] at eq
  have rs := (Nat.pow_left_inj (by decide : 2≠0)).mp eq
  have large : 1<R := by
    have := U.gap (z:=z) (by omega) hn
    by_contra! sm
    have := Nat.pow_le_pow_left sm 2
    omega
  have ls : R<S := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    nlinarith only [this,r,s,lt,zp]
  rw [r,s,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at co
  rw [r,s,←pow_mul] at pell
  have tr : U z (n+1)-U z n=(R:ℤ)^2 := by rw [f,r];simp
  have even : z%2=0 := by
    by_contra h
    exact no_odd_trace hz (by omega) idx tr
  exact ⟨idx,even,R,S,B,rs,co,large,ls,tr,b,
    by rw [zz];exact_mod_cast s.symm,by omega,pell⟩

#print axioms trace_squares
end ErdosWoods.Three.Benelux.Vieta
