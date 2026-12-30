import Three.BeneluxTraceCharacter
import Three.BeneluxOrbitChain
import Three.BeneluxCenterClassify

/-!
# The square class of the trace parameter

Testing the stripped equation against all odd-index terms shows that the
trace parameter z and the index n+1 have the same squarefree part.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open scoped NumberTheorySymbols

theorem stripped_class {z m j : ℕ} (hz : 0<z) (ez : 8∣z) (odd : Odd m)
    {X : ℤ} (eq : (2^j*(z:ℤ))*U z m=X^2) : IsSquare (2^j*z*m) := by
  have om := Nat.odd_iff.mp odd
  have pm : 0<m := by omega
  apply square_test (by positivity)
  intro n on'
  have p : 0<(z:ℤ) := by omega
  have e : (8:ℤ)∣z := by exact_mod_cast ez
  have h : (U z n).toNat ≡ n [MOD z] := by
    apply Int.natCast_modEq_iff.mp
    rw [U.cast _ p]
    exact U.at_parameter _ _
  have h8 : (U z n).toNat%8=n%8 := h.of_dvd ez
  have even : (U z n).toNat%2=1 := by omega
  have two := symbol_move (a:=2) (by decide) even h8 (by exact Nat.ModEq.of_dvd (by omega : 2∣z) h)
  have sg := congrArg (fun x : ℤ => J(x | (U z n).toNat)) eq
  change J((2^j*(z:ℤ))*U z m | (U z n).toNat)=J(X^2 | (U z n).toNat) at sg
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.pow_left,
    U.jacobi_odd _ p e m n om on',symbol_move hz even h8 h] at sg
  rw [Nat.cast_ofNat] at two
  rw [two] at sg
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.mul_left,jacobiSym.pow_left,sg]
  exact sq_nonneg _

theorem orbit_class {z : ℕ} {X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) : IsSquare (z*(n+1)) := by
  have p : 0<(z:ℤ) := by omega
  have e : (2:ℤ)∣z := by exact_mod_cast even
  have high := (even_trace p e dx eq sq).1
  obtain ⟨j,r,odd,idx⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
  obtain ⟨Y,hY⟩ := (orbit_chain p e dx eq sq idx).1
  rw [idx,←mul_assoc,mul_comm z]
  exact stripped_class pos (by omega) odd hY

#print axioms orbit_class
end ErdosWoods.Three.Benelux.Vieta
