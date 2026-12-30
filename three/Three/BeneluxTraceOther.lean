import Three.BeneluxTraceOdd

/-!
# Excluding prime factors of the other odd index

If a prime p not congruent to one modulo eight divides 2n+1, the
square condition gives another square at p, over the larger parameter
obtained by taking the trace at (2n+1)/p.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem trace_odd_high {z : ℤ} (lo : 16≤z) {r : ℕ} (rp : 0<r) :
    5776≤traceU z (2*r+1)-2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  have e := deltaU_trace z (l+1)
  have p := deltaU_pos (z:=z) (by omega) l
  have c := U.cast z (by omega) l
  have lb : 17 ≤ deltaU z (l+1) := by
    unfold deltaU at p ⊢
    rw [U.eq_3 z l]
    nlinarith only [p,lo,show 1 ≤ U z (l+1) by omega]
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide : (0:ℤ)≤17) lb 2)
    (show 0≤z+4 by omega)
  linarith only [e,d,lo]

theorem deltaU_stride {z b : ℤ} {n k : ℕ} (lo : 16≤z) (ev : 16∣z)
    (sq : U z (n+1)-U z n=b^2)
    (hp : (2*k+1).Prime) (mod8 : (2*k+1)%8 ≠1) (d : 2*k+1∣2*n+1) :
    ∃ c u:ℤ, 16∣c ∧ z≤c ∧ (2*k+1<2*n+1 → 5776≤c) ∧ deltaU c k=u^2 := by
  obtain ⟨v,hv⟩ := d
  have odd := (Nat.odd_mul.mp (show Odd ((2*k+1)*v) by rw [←hv];simp)).2
  obtain ⟨r,rfl⟩ := odd
  rw [mul_comm (2*k+1)] at hv
  have cr := trace_grows (z:=z) (by omega) (2*r+1) (by omega)
  rcases deltaU_prime (by omega : 0<z) (by omega) hv hp sq with ⟨u,h⟩|⟨bad,_⟩
  · refine ⟨_,u,ev.trans (trace_dvd z (2*r+1)),by omega,?_,h⟩
    intro lt
    apply trace_odd_high lo
    by_contra! hr
    rw [show r=0 by omega] at hv
    simp at hv
    omega
  exact (mod8 bad).elim

theorem orbit_other {z b : ℤ} {n : ℕ} (lo:16≤z) (ev:16∣z) (big:26≤n)
    (sq : U z (n+1)-U z n=b^2) :
    ¬5∣2*n+1 ∧ ¬13∣2*n+1 ∧ ¬29∣2*n+1 ∧ ¬37∣2*n+1 := by
  refine ⟨fun d => ?_,fun d => ?_,fun d => ?_,fun d => ?_⟩
  · obtain ⟨c,u,e,high,_,h⟩ := deltaU_stride (k:=2) lo ev sq (by decide) (by decide) d
    exact Bracket.minus5 (x:=u) (lo.trans high) e h
  · obtain ⟨c,u,e,high,_,h⟩ := deltaU_stride (k:=6) lo ev sq (by decide) (by decide) d
    exact Bracket.minus13 (x:=u) (lo.trans high) e h
  · obtain ⟨c,u,e,high,_,h⟩ := deltaU_stride (k:=14) lo ev sq (by decide) (by decide) d
    exact Bracket.minus29 (x:=u) (lo.trans high) e h
  · obtain ⟨c,u,e,_,high,h⟩ := deltaU_stride (k:=18) lo ev sq (by decide) (by decide) d
    exact Bracket.minus37 (x:=u) (le_trans (by decide) (high (by omega))) e h

#print axioms orbit_other
end ErdosWoods.Three.Benelux.Vieta
