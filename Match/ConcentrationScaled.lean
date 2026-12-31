import Match.ConcentrationAway

/-!
# A short representative after retaining the full power of p

Write D for the p-part of the excess E. When X ≥ 2^454 (E/D)^5 the
gap multiplier satisfies s < 128 D and s³ < X². The power of p dividing
V includes the ninth power of the p-part of X in addition to D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1200
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Concentration Real Comparison.Orders

namespace SinglePrime

theorem strong {x y p s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (sp : 0<s)
    (big : 2^454*(tenExcess (x+1) (y+1)/p^((tenExcess (x+1) (y+1)).factorization p))^5≤x+1) :
    let D := p^((tenExcess (x+1) (y+1)).factorization p)
    1<D ∧ s<2^7*D ∧ s^3<(x+1)^2 := by
  let X := x+1
  let Y := y+1
  let E := tenExcess X Y
  intro D
  let F := E/D
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have pp := pr.pos
  have ep : 0<E := tenExcess_pos yp
  have dp : 0<D := Nat.pow_pos pp
  have ed : E=F*D := (Nat.div_mul_cancel (pr.pow_dvd_iff_le_factorization ep.ne' |>.mpr
    (le_refl (E.factorization p)))).symm
  have fp : 0<F := Nat.pos_of_mul_pos_right (ed ▸ ep : 0<F*D)
  have lf := log_nonneg (show (1:ℝ)≤F by exact_mod_cast fp)
  have split : log E=log F+log D := by
    rw [ed,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have bound := log_le_log (by positivity : (0:ℝ)<2^454*(F:ℝ)^5)
    (show 2^454*(F:ℝ)^5≤X by exact_mod_cast (show 2^454*F^5≤X from big))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have z := heights lt same div gap
  rw [←Nat.cast_succ] at z
  change 8*log X < 1080*log 2 + 13*log E ∧
    log s ≤ 0.332993*log X + 32*log 2 + 0.10166*log E ∧
    log s ≤ 0.596992*log X + 31*log 2 at z
  obtain ⟨mass,tight,upper⟩ := z
  refine ⟨?_,?_,?_⟩
  · by_contra! t
    have u : log D=0 := by rw [show D=1 by omega,Nat.cast_one,log_one]
    linarith only [mass,u,split,lf,bound,log_two_gt_d9]
  · have h : (s:ℝ)<2^7*D := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [mass,tight,split,lf,bound,log_two_gt_d9]
    exact_mod_cast h
  · have h : (s:ℝ)^3<(X:ℝ)^2 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [upper,lf,bound,log_two_gt_d9]
    change s^3<X^2
    exact_mod_cast h

end SinglePrime

theorem match_concentration_scaled {x y p r a b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (bp : 0<b)
    (small : 2^7*(max a b)^2≤p^(9*(x+1).factorization p))
    (high : (x+1)^2*((max a b)^2)^3≤(p^r)^3)
    (cong : (b*(x+1))^2 ≡ a^2 [MOD p^r]) :
    let E := tenExcess (x+1) (y+1)
    x+1 < 2^454*(E/p^(E.factorization p))^5 := by
  intro E
  by_contra! big
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨nz,u,w⟩ := SinglePrime.strong lt same div pr gap (by omega) big
  let A := max a b
  have ap : 0<A := bp.trans_le (le_max_right a b)
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  have e : 0<E.factorization p :=
    Nat.pos_of_ne_zero (fun h => by change 1<p^(E.factorization p) at nz;rw [h,pow_zero] at nz;omega)
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  let k := 9*(x+1).factorization p + E.factorization p
  have dvd : p^k∣V := by
    apply (pr.pow_dvd_iff_le_factorization vp.ne').mpr
    unfold k
    unfold E at e ⊢
    rw [tenExcess_factorization xp yp,v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply] at e ⊢
    omega
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have lim : s*A^2 < p^r := by
    by_contra! h
    have g := Nat.pow_le_pow_left h 3
    rw [mul_pow] at g
    exact (Nat.mul_lt_mul_of_pos_right w (show 0<(A^2)^3 by positivity)).not_ge
      (high.trans g)
  have cost : p^k≤s*A^2 := far (by omega) bp form cong dvd lim
  exact cost.not_gt (calc
    s*A^2 < (2^7*p^(E.factorization p))*A^2 := Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos ap)
    _ = (2^7*A^2)*p^(E.factorization p) := by ring
    _ ≤ p^(9*(x+1).factorization p)*p^(E.factorization p) := Nat.mul_le_mul_right _ small
    _ = p^k := (pow_add _ _ _).symm)

#print axioms match_concentration_scaled
end ErdosWoods.Three
