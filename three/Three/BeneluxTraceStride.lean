import Three.BeneluxTraceStep

/-!
# Descent of the square test through arbitrary odd stride quotients

The parameter c on a stride k has discriminant z(z+4)U(k)².
At every odd test index, the new term agrees with its index modulo
the entire discriminant. Jacobi transfer therefore applies even with
the old factor U(k) in the numerator.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open scoped NumberTheorySymbols

theorem U.at_discriminant (c : ℤ) (n : ℕ) (odd : n%2=1) :
    U c n ≡ (n:ℤ) [ZMOD c*(c+4)] := by
  obtain ⟨m,rfl⟩ := Nat.odd_iff.mpr odd
  suffices ∀ i : ℕ, U c (2*i+1) ≡ (↑(2*i+1:ℕ):ℤ) [ZMOD c*(c+4)] ∧
      U c (2*i+3) ≡ (↑(2*i+3:ℕ):ℤ) [ZMOD c*(c+4)] from (this m).1
  intro i
  induction i with
  | zero =>
    refine ⟨by simp [U],?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-1,?_⟩
    simp [U];ring
  | succ i ih =>
    have step : U c (2*i+3+2)+U c (2*i+1)=(2+c*(c+4))*U c (2*i+3) := by
      have h := (U.stride c 2 (2*i+1)).1
      rw [show traceU c 2=2+c*(c+4) by simp [traceU,U];ring,
        show 2+(2*i+1)=2*i+3 by omega,show 2*2+(2*i+1)=2*i+3+2 by omega] at h
      linarith only [h]
    rw [show 2*i.succ+1=2*i+3 by omega,show 2*i.succ+3=2*i+3+2 by omega]
    refine ⟨ih.2,?_⟩
    rw [show U c (2*i+3+2)=(2+c*(c+4))*U c (2*i+3)-U c (2*i+1) by linarith only [step]]
    have e : 2+c*(c+4) ≡ 2 [ZMOD c*(c+4)] := by simp [Int.ModEq]
    convert (e.mul ih.2).sub ih.1 using 1
    push_cast;ring

theorem stride_class {c A Y : ℤ} {d : ℕ} (hc : 0<c) (ec : 8∣c) (ha : 0<A)
    (da : A∣c*(c+4)) (od : Odd d) (eq : A*U c d=Y^2) :
    IsSquare (A.toNat*d) := by
  have hd := Nat.odd_iff.mp od
  apply square_test (Nat.mul_pos (by omega) (by omega))
  intro n hn
  have h := U.at_discriminant c n hn
  rw [←U.cast c hc n] at h
  have e : (U c n).toNat%8=n%8 := Int.natCast_modEq_iff.mp
    (h.of_dvd (dvd_mul_of_dvd_left ec _))
  have m : (U c n).toNat ≡ n [MOD A.toNat] := Int.natCast_modEq_iff.mp
    (h.of_dvd (by rw [Int.toNat_of_nonneg ha.le];exact da))
  have l := symbol_move (by omega : 0<A.toNat) (by omega) e m
  rw [Nat.cast_mul,jacobiSym.mul_left,←l,←U.jacobi_odd c hc ec d n hd hn,
    Int.toNat_of_nonneg ha.le,←jacobiSym.mul_left,eq,jacobiSym.pow_left]
  exact sq_nonneg _

private theorem cancel {a b k : ℕ} (pk : 0<k)
    (ha : IsSquare (k*a)) (hb : IsSquare (k*b)) : IsSquare (a*b) := by
  obtain ⟨r,h⟩ := ha.mul hb
  rw [mul_mul_mul_comm,←sq,←sq] at h
  have d := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show k^2∣r^2 by rw [←h];exact dvd_mul_right _ _)
  obtain ⟨u,rfl⟩ := d
  rw [mul_pow] at h
  exact ⟨u,by rw [←sq];exact Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

theorem U.divisor_class {z X : ℤ} {j k d : ℕ} (pz : 0<z) (ez : 8∣z) (pj : j≤2)
    (pk : 0<k) (ok : Odd k) (od : Odd d)
    (eq : (2^j*z)*U z (k*d)=X^2) : IsSquare (k*(U z k).toNat) := by
  have c := trace_grows pz k pk
  have u : 0<U z k := by
    have a := U.cast z pz k
    have b := U.growth (z:=z) (by omega) (k-1)
    rw [show k-1+1=k by omega] at b
    omega
  have da : 2^j*z*U z k ∣ (traceU z k-2)*(traceU z k-2+4) := by
    rw [trace_norm,mul_comm z (z+4)]
    exact mul_dvd_mul (mul_dvd_mul ((pow_dvd_pow (2:ℤ) pj).trans
      (by omega : 2^2 ∣ z+4)) dvd_rfl) (dvd_pow_self _ (by decide))
  have a := stride_class (by omega) (ez.trans (trace_dvd z k)) (by positivity) da od
    (by rw [U.compose,←mul_assoc] at eq;exact eq : 2^j*z*U z k*U (traceU z k-2) d=X^2)
  lift z to ℕ using pz.le
  have b := stripped_class (by omega : 0<z) (by omega : 8∣z) (ok.mul od) eq
  have e : ((2:ℤ)^j*z*U z k).toNat=2^j*z*(U z k).toNat := by
    zify
    rw [Int.toNat_of_nonneg (by positivity),U.cast _ pz]
  rw [e,mul_right_comm] at a
  rw [mul_comm k,←mul_assoc] at b
  have pd := Nat.odd_iff.mp od
  have pdp : 0<d := by omega
  have pzp : 0<z := by omega
  exact cancel (by positivity) b a

theorem orbit_divisor {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2)
    {k : ℕ} (odd : Odd k) (dk : k∣n+1) : IsSquare (k*(U z k).toNat) := by
  have d := (even_trace pos even dx eq sq).1
  obtain ⟨j,r,od,idx⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+1≠0)
  obtain ⟨Y,h⟩ := (orbit_chain pos even dx eq sq idx).1
  have j2 : j≤2 := by
    by_contra! high
    apply orbit_no_eight pos even dx eq sq
    rw [idx]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
  have co := (Nat.coprime_two_right.mpr odd).pow_right j
  obtain ⟨a,rfl⟩ := co.dvd_of_dvd_mul_left (idx ▸ dk : k∣2^j*r)
  have op := Nat.odd_iff.mp odd
  have oa := Nat.odd_iff.mp od
  rw [Nat.mul_mod,op,one_mul,Nat.mod_mod] at oa
  exact U.divisor_class pos (by omega) j2 (by omega) odd (Nat.odd_iff.mpr oa) h

#print axioms orbit_divisor
end ErdosWoods.Three.Benelux.Vieta
