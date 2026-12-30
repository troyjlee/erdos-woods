import Three.BeneluxTraceSplit

/-!
# The odd prime test at even indices

If 2p divides the index, set a equal to the trace at stride m/(2p).
At twice that stride the new parameter is a²−4, which is a multiple
of the old discriminant. In particular the minus factor has to be
a square, even when p divided z+4.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem remove_square {A d B : ℕ} (pa : 0<A) (aux : IsSquare (A*d))
    (prod : IsSquare (A*B)) : IsSquare (d*B) := by
  obtain ⟨v,h⟩ := aux.mul prod
  rw [mul_mul_mul_comm,←sq,←sq] at h
  have l := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show A^2∣v^2 by rw [←h];exact dvd_mul_right _ _)
  obtain ⟨u,rfl⟩ := l
  rw [mul_pow] at h
  exact ⟨u,by rw [←sq];exact Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

theorem U.stride_factor {z Y : ℤ} {r d : ℕ} (pos : 0<z) (ev : 8∣z) (pr : 0<r)
    (odd : Odd d) (prod : z*U z (r*d)=Y^2) :
    IsSquare (d*(U (traceU z r-2) d).toNat) := by
  have c := trace_grows pos r pr
  have up : 0<U z r := by
    have h := U.growth (z:=z) (by omega) (r-1)
    rw [show r-1+1=r by omega] at h
    have f := U.cast z pos r
    omega
  have dv : z*U z r∣(traceU z r-2)*(traceU z r-2+4) := by
    rw [trace_norm]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  rw [U.compose,←mul_assoc] at prod
  have p : 0<z*U z r := by positivity
  have h := stride_class (by omega) (ev.trans (trace_dvd z r)) p dv odd prod
  apply remove_square (by omega) h
  refine ⟨Y.natAbs,?_⟩
  zify
  rw [Int.toNat_of_nonneg p.le,U.cast _ (by omega),←sq,sq_abs,prod]

theorem orbit_even_prime {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2)
    {k : ℕ} (hp : (2*k+1).Prime) (dp : 2*(2*k+1)∣n+1) :
    ∃ A u : ℤ, z+2≤A ∧ 16∣A-2 ∧ ((↑(2*k+1:ℕ):ℤ)∣A-2 ∨ (↑(2*k+1:ℕ):ℤ)∣A+2) ∧
      U (A^2-4) (k+1)-U (A^2-4) k=u^2 := by
  have hi := (even_trace pos even dx eq sq).1
  have d := orbit_primes pos even dx eq sq hp ((dvd_mul_left _ _).trans dp)
  obtain ⟨r,idx⟩ := dp
  have rp : 0<r := by by_contra! h;rw [show r=0 by omega,mul_zero] at idx;omega
  have po := trace_grows pos r rp
  let A := traceU z r
  have pp : 0<A^2-4 := by dsimp [A];nlinarith
  have norm : A^2-4=z*(z+4)*(U z r)^2 := by
    dsimp [A];linear_combination trace_norm z r
  have dc : (↑(2*k+1:ℕ):ℤ) ∣ A^2-4 := by
    rw [norm]
    exact dvd_mul_of_dvd_left (d.elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)) _
  have ev : 2∣A^2-4 := by rw [norm];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left even _) _
  obtain ⟨⟨Y,t⟩,_⟩ := orbit_chain pos even dx eq sq (j:=0) (r:=n+1) (by simp)
  rw [pow_zero,one_mul,idx,show 2*(2*k+1)*r=2*r*(2*k+1) by ring] at t
  have h := U.stride_factor pos (by omega) (by omega) (Nat.odd_iff.mpr (by omega)) t
  rw [trace_double,show traceU z r ^ 2-2-2=A^2-4 by dsimp [A];ring] at h
  obtain ⟨u,f⟩ := (U.split pp ev h).1 (fun p pr dv =>
    (Nat.prime_dvd_prime_iff_eq pr hp).mp dv ▸ dc)
  refine ⟨A,u,po,hi.trans (trace_dvd z r),?_,f⟩
  apply (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
  rwa [show (A-2)*(A+2)=A^2-4 by ring]

#print axioms orbit_even_prime
end ErdosWoods.Three.Benelux.Vieta
