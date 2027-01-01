import Match.RadicalWeighted
import Match.ExcessShort

/-! # Charging the other tenfold primes separately in a signed residue test -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 12000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Concentration Real Comparison.Orders

namespace RadicalExcess

theorem transfer {X s H T A F D : ℕ}
    (sp : 0<s) (hp : 3≤H) (tp : 0<T) (ap : 0<A) (fp : 0<F) (dp : 0<D)
    (ratio : log s + 0.2824*log X < log (F*D:ℕ) + 0.33*log (H*T:ℕ) + 92.5*log 2)
    (high : 2^1455*(A*F)^18*T^6≤X^5) : s*A<H^7*D := by
  have pos : 0<H := by omega
  have b := log_le_log (by positivity : (0:ℝ)<2^1455*((A:ℝ)*F)^18*(T:ℝ)^6)
    (show 2^1455*((A:ℝ)*F)^18*(T:ℝ)^6 ≤ (X:ℝ)^5 by exact_mod_cast high)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_mul (by positivity) (by positivity)] at b
  norm_num only [Nat.cast_ofNat] at b
  push_cast at ratio
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at ratio
  have h := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤H by exact_mod_cast hp)
  have t := log_nonneg (show (1:ℝ)≤T by exact_mod_cast tp)
  have a := log_nonneg (show (1:ℝ)≤A by exact_mod_cast ap)
  have f := log_nonneg (show (1:ℝ)≤F by exact_mod_cast fp)
  have z : (s:ℝ)*A<(H:ℝ)^7*D := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ratio,b,t,a,f,h,log_three_gt_d9,log_two_lt_d9]
  exact_mod_cast z

theorem parts {X E F D A T : ℕ} (ep : 0<E) (ap : 0<A) (tp : 0<T) (split : E=F*D)
    (mass : X^8 < 2^1080*E^13) (high : 2^1455*(A*F)^18*T^6≤X^5) :
    2^291≤X ∧ 1<D := by
  have dp := Nat.pos_of_mul_pos_left (split ▸ ep : 0<F*D)
  have fp := Nat.pos_of_mul_pos_right (split ▸ ep : 0<F*D)
  have u := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos ap fp) (n:=18))).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos tp)).trans high)
  refine ⟨(Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp ?_,?_⟩
  · rw [←pow_mul]
    exact u
  by_contra! small
  rw [show D=1 by omega,mul_one] at split
  subst F
  apply (Nat.pow_lt_pow_left mass (by decide : 5≠0)).not_ge
  calc
    _ = 2^5400*E^65 := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ (2^1455)^8*((A*E)^18)^8 :=
      Nat.mul_le_mul (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by decide))
        (by
          rw [←pow_mul]
          exact (Nat.pow_le_pow_right ep (by decide : 65≤18*8)).trans
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ap) _))
    _ = (2^1455*(A*E)^18)^8 := (mul_pow _ _ _).symm
    _ ≤ (X^5)^8 := Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos tp)).trans high) _
    _ = _ := by rw [←pow_mul,←pow_mul]

end RadicalExcess

theorem match_weighted_short {x y p e L k A b : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (center : x+1=p^e*L)
    (bp : 0<b) (bs : b≤(p^e)^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)]) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    let P := highPart (x+1) (y+1)
    let T := P/p^(P.factorization p)
    2^1455*(A*F)^18*T^6≤(x+1)^5 → ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3 := by
  intro E F P T high
  let D := p^(E.factorization p)
  let u := (x+1).factorization p
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have es : 0<E := tenExcess_pos yp
  have ap : 0<A := by omega
  have split : E=F*D := (Nat.div_mul_cancel
    ((hp.pow_dvd_iff_le_factorization es.ne').mpr (le_refl (E.factorization p)))).symm
  have fp := Nat.pos_of_mul_pos_right (split ▸ es : 0<F*D)
  have pp : 0<P := highPart_pos _ _
  have sub : P=p^(P.factorization p)*T :=
    (Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization pp.ne').mpr le_rfl)).symm
  have tp := Nat.pos_of_mul_pos_left (sub ▸ pp : 0<p^(P.factorization p)*T)
  obtain ⟨big,nz⟩ := RadicalExcess.parts es ap tp split (match_high_mass lt same div).1 high
  have de : 0<E.factorization p := by
    by_contra! h
    unfold D at nz
    rw [show E.factorization p=0 by omega,pow_zero] at nz
    omega
  have le : e≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp ⟨L,center⟩
  have sel : 10*u≤(y+1).factorization p := by
    unfold E at de
    rw [tenExcess_factorization xp yp] at de
    unfold u
    omega
  have pu : 3≤p^u := by
    rcases eq_or_lt_of_le hp.two_le with two|three
    · have d : 2∣highPart (x+1) (y+1) := by
        rw [two]
        exact (dvd_pow_self p (show u≠0 by omega)).trans (highPart_full hp sel)
      have eight := ((match_high_split lt same div).2.1 d).trans (highPart_dvd _ _)
      have ex : 3≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp
        (show p^3∣x+1 by rw [←two];exact eight)
      exact (by rw [←two];decide : 3≤p^3).trans (Nat.pow_le_pow_right hp.pos ex)
    exact (show 3≤p from three).trans (Nat.le_self_pow (by omega : u≠0) _)
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have pr : P=p^u*T := by
    have h : P.factorization p=u := by
      unfold P
      rw [highPart_factorization,ite_eq_left sel]
    exact sub.trans (by rw [h])
  have ratio := (RadicalExcess.logs lt same div gap (by omega)).2
  change log s + 0.2824*log (x+1:ℕ) < log E + 0.33*log P + 92.5*log 2 at ratio
  rw [split,pr] at ratio
  have size := RadicalExcess.transfer (by omega : 0<s) pu tp ap fp (by omega : 0<D) ratio high
  obtain ⟨V,v⟩ := div 1 (by decide)
  have dvd : (p^u)^9*D∣V :=
    (Nat.mul_dvd_mul (dvd_refl _) (show D∣E from ⟨F,split.trans (mul_comm _ _)⟩)).trans
      (Excess.paid v (highPart_full hp sel))
  let d := 9*(u-e)+E.factorization p
  have pay : p^(9*e+d)∣V := by
    unfold D at dvd
    rw [←pow_mul,←pow_add] at dvd
    rwa [show 9*e+d=u*9+E.factorization p by unfold d;omega]
  refine ⟨s,lo,gap,?_,?_⟩
  · by_contra! width
    have small := cofactor_power (by omega) (Excess.form lt v (by omega) gap)
      center pay bp bs left right rel width
    apply (small.trans size).not_ge
    unfold D
    rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hp.pos (by unfold d;omega)
  have part := Nat.le_of_dvd (highPart_pos _ _) ((Nat.pow_dvd_pow p le).trans
    (highPart_full hp sel))
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ part) _).trans_lt
    (match_multiplier_ninth lt same div gap (by omega)).1

#print axioms match_weighted_short
end ErdosWoods.Three
