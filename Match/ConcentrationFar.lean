import Match.ConcentrationCandidates
import Three.BeneluxConcentrationFar

/-!
# Forcing excess away from a specified prime

Suppose (bX)² and a² coincide modulo a power of p at least X^(3/4)
with a,b at most X^(1/20). The part of E away from p must then
grow at least as (X/2^820)^(1/9).
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1500
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Concentration Real Comparison.Orders

theorem match_concentration_far {x y p r a b : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (dx : p∣x+1) (bp : 0<b)
    (small : (max a b)^20≤x+1) (high : (x+1)^3≤(p^r)^4)
    (cong : (b*(x+1))^2 ≡ a^2 [MOD p^r]) :
    let E := tenExcess (x+1) (y+1)
    x+1 < 2^820*(E/p^(E.factorization p))^9 := by
  let X := x+1
  let Y := y+1
  let A := max a b
  let E := tenExcess X Y
  let D := p^(E.factorization p)
  let F := E/D
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have ap : 0<A := bp.trans_le (le_max_right a b)
  have pp := pr.pos
  have ep : 0<E := tenExcess_pos yp
  have dp : 0<D := by unfold D;positivity
  have ed : E=F*D := (Nat.div_mul_cancel (pr.pow_dvd_iff_le_factorization ep.ne' |>.mpr
    (le_refl (E.factorization p)))).symm
  have fp : 0<F := Nat.pos_of_mul_pos_right (ed ▸ ep : 0<F*D)
  have lf := log_nonneg (show (1:ℝ)≤F by exact_mod_cast fp)
  have split : log E=log F+log D := by
    rw [ed,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change X < 2^820*F^9
  by_contra! bad
  have big := log_le_log (by positivity : (0:ℝ)<2^820*(F:ℝ)^9)
    (show 2^820*(F:ℝ)^9≤X by exact_mod_cast bad)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at big
  have short := log_le_log (by positivity : (0:ℝ)<(A:ℝ)^20)
    (show (A:ℝ)^20≤X by exact_mod_cast small)
  rw [log_pow] at short
  have large := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^3)
    (show (X:ℝ)^3≤((p:ℝ)^r)^4 by exact_mod_cast high)
  rw [log_pow,log_pow] at large
  norm_num only [Nat.cast_ofNat] at big short large
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have sp : 0<s := by omega
  have z := SinglePrime.heights lt same div gap
  rw [←Nat.cast_succ] at z
  change 8*log X < 1080*log 2 + 13*log E ∧
    log s ≤ 0.332993*log X + 32*log 2 + 0.10166*log E ∧
    log s ≤ 0.596992*log X + 31*log 2 at z
  obtain ⟨mass,tight,upper⟩ := z
  have nz : 1<D := by
    by_contra! t
    have u : log D=0 := by rw [show D=1 by omega,Nat.cast_one,log_one]
    linarith only [mass,u,split,lf,big,log_two_gt_d9]
  have lim : s*A^2<p^r := by
    have e : (s:ℝ)*(A:ℝ)^2 < (p:ℝ)^r := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [upper,large,short,big,lf,log_two_gt_d9]
    exact_mod_cast e
  obtain ⟨V,v⟩ := div 1 (by decide)
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have low : 2^9*D ≤ s*A^2 :=
    excess_far pr xp yp v dx (by omega) bp form cong lim nz
  have u := log_le_log (by positivity : (0:ℝ)<2^9*D)
    (show 2^9*(D:ℝ) ≤ (s:ℝ)*(A:ℝ)^2 by exact_mod_cast low)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at u
  norm_num only [Nat.cast_ofNat] at u
  linarith only [mass,tight,short,lf,big,split,u,log_two_gt_d9]

#print axioms match_concentration_far
end ErdosWoods.Three
