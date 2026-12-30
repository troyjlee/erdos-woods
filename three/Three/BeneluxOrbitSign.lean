import Three.BeneluxOrbitShift
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A nonsquare factor of the zero orbit for odd z

Let D(n)=U(n+1)−U(n). The four residues of n modulo four reduce
D(n) to the negatives of D(0), D(1), D(−2), D(−1) modulo a suitable
trace. These values are −1 and −(z+1). Both have Jacobi symbol −1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open scoped NumberTheorySymbols

private theorem divisor_sign {L d : ℕ} (hL : L%8=7) (hd : 0<d)
    (res : (L:ℤ) ≡ -1 [ZMOD (d:ℤ)]) : J((d:ℤ) | L)=1 := by
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have ol : L%2=1 := by omega
  have om := Nat.odd_iff.mp odd
  have dy := jacobiSym.at_two (Nat.odd_iff.mpr ol)
  rw [ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega),ite_eq_left (by omega)] at dy
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.pow_left,dy,one_pow,one_mul]
  have neg := jacobiSym.mod_left' (res.of_dvd
    (by rw [Nat.cast_mul];exact dvd_mul_left (m:ℤ) _ : (m:ℤ) ∣ (↑(2^k*m:ℕ):ℤ)))
  rw [jacobiSym.at_neg_one odd,ZMod.χ₄_nat_eq_if_mod_four] at neg
  rw [←jacobiSym.quadratic_reciprocity_if om ol,neg]
  split_ifs <;> omega

private theorem trace_neg {L d X : ℤ} (p : 3 ≤ L) (hL : L%8=7)
    (hd : 0<d) (res : L ≡ -1 [ZMOD d]) (sq : X^2 ≡ -d [ZMOD L]) : False := by
  lift L to ℕ using (by omega)
  lift d to ℕ using (by omega)
  have mod8 : L%8=7 := by omega
  have sg := divisor_sign mod8 (by omega : 0<d) res
  have j := jacobiSym.mod_left' sq
  rw [jacobiSym.pow_left,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    sg,mul_one,ZMod.χ₄_nat_eq_if_mod_four] at j
  have h := sq_nonneg J(X | L)
  split_ifs at j <;> omega

theorem no_odd_trace {z : ℤ} {n : ℕ} {X : ℤ}
    (pos : 0 < z) (odd : z%2=1) (hn : 2 ≤ n)
    (eq : U z (n+1) - U z n = X^2) : False := by
  rcases (show 4 ∣ n ∨ 4 ∣ n-1 ∨ 4 ∣ n+2 ∨ 4 ∣ n+1 by omega) with h|h|h|h
  · obtain ⟨L,p,a,_,b,c⟩ := trace_witness pos odd (by omega) h
    apply trace_neg (X:=X) p a (by decide : (0:ℤ)<1) (by simp [Int.ModEq])
    rw [←eq];simpa using c.sub b
  · obtain ⟨L,p,a,d,b,c⟩ := trace_witness pos odd (by omega) h
    rw [show n-1+1=n by omega] at c
    apply trace_neg (X:=X) p a (by omega : 0<z+1) d
    rw [←eq,show U z (n+1)=(z+2)*U z n-U z (n-1) by
      simpa [show n-1+1=n by omega,show n-1+2=n+1 by omega] using U.eq_3 z (n-1)]
    convert ((c.mul_left (z+2)).sub b).sub c using 1
    ring
  · obtain ⟨L,p,a,d,b,c⟩ := trace_witness pos odd (by omega) h
    have u : U z (n+1) ≡ 1 [ZMOD L] := by
      rw [U.eq_3 z (n+1)] at c
      convert (b.mul_left (z+2)).sub c using 1 <;> ring
    apply trace_neg (X:=X) p a (by omega : 0<z+1) d
    rw [←eq]
    rw [U.eq_3 z n] at b
    convert u.sub ((u.mul_left (z+2)).sub b) using 1 <;> ring
  obtain ⟨L,p,a,_,b,c⟩ := trace_witness pos odd (by omega) h
  apply trace_neg (X:=X) p a (by decide : (0:ℤ)<1) (by simp [Int.ModEq])
  rw [←eq]
  rw [U.eq_3 z n] at c
  convert b.sub ((b.mul_left (z+2)).sub c) using 1 <;> ring

#print axioms no_odd_trace
end ErdosWoods.Three.Benelux.Vieta
