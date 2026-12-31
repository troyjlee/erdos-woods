import Match.ConcentrationFactor
import Three.BeneluxConcentrationCofactor
import Three.BeneluxConcentrationEndpoint

/-! # Signed residues and the excess shared by several primes -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Concentration Real Comparison.Orders

namespace Excess
variable {x y s V : ℕ}

theorem form (lt : x<y) (v : y+1=(x+1)*V) (lo : 2≤s)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) : 2*V+(s-2)=s*(x+1)^2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
  linarith only [v,gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel lo)]

theorem paid {R : ℕ} (v : y+1=(x+1)*V) (d : R∣highPart (x+1) (y+1)) :
    R^9*tenExcess (x+1) (y+1)∣V := by
  have xp : 0<x+1 := by omega
  have a := highPart_excess xp (by omega : 0<y+1) ⟨V,v⟩
  rw [mul_assoc] at a
  exact (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd d 9) (dvd_refl _)).trans
    (Nat.dvd_of_mul_dvd_mul_left xp (by rwa [←v]))

theorem heights (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (ss : 0<s)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    let X := x+1
    let E := tenExcess X (y+1)
    s^32*X^7 < 2^3413*E^32 ∧ s^5 < 2^155*X^3 ∧ (2^454≤X → s<2^7*E) := by
  intro X E
  have xp : 0<X := by unfold X;omega
  have ep : 0<E := tenExcess_pos (by omega)
  have h := SinglePrime.heights lt same div gap
  rw [←Nat.cast_succ] at h
  change 8*log X < 1080*log 2 + 13*log E ∧
    log s ≤ 0.332993*log X + 32*log 2 + 0.10166*log E ∧
    log s ≤ 0.596992*log X + 31*log 2 at h
  obtain ⟨mass,tight,upper⟩ := h
  have l := log_nonneg (show (1:ℝ)≤X by exact_mod_cast xp)
  refine ⟨?_,?_,?_⟩
  · have a : (s:ℝ)^32*(X:ℝ)^7<2^3413*(E:ℝ)^32 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [mass,tight,l,log_two_gt_d9]
    exact_mod_cast a
  · have a : (s:ℝ)^5<2^155*(X:ℝ)^3 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      have hx : 1<X := by
        have z : x∣y := div 0 (by decide)
        by_contra! bad
        unfold X at bad
        rw [show x=0 by omega,zero_dvd_iff] at z
        omega
      have pos := log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      linarith only [upper,pos]
    exact_mod_cast a
  intro big
  have cost := log_le_log (by positivity : (0:ℝ)<2^454)
    (show (2:ℝ)^454≤X by exact_mod_cast big)
  rw [log_pow] at cost
  have a : (s:ℝ)<2^7*E := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat] at cost ⊢
    linarith only [mass,tight,cost,log_two_gt_d9]
  exact_mod_cast a

end Excess

theorem match_concentration_joint {x y R L M b A : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (center : x+1=R*L) (sel : R∣highPart (x+1) (y+1))
    (bp : 0<b) (bs : b≤R^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*L^2 ≡ a [ZMOD M]) :
    let E := tenExcess (x+1) (y+1)
    let G := (R^7*E).gcd M
    G^32*(x+1)^7 < 2^3413*(A*E)^32 ∧ (2^454≤x+1 → G<2^7*A*E) := by
  intro E G
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨V,v⟩ := div 1 (by decide)
  have cost : G<s*A := cofactor_gcd (by omega) (Excess.form lt v (by omega) gap)
    center (Excess.paid v sel) bp bs left right rel
  obtain ⟨h,_,u⟩ := Excess.heights lt same div (by omega) gap
  have ap : 0<A := by omega
  constructor
  · calc
      _ ≤ (s*A)^32*(x+1)^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cost.le _)
      _ = s^32*(x+1)^7*A^32 := by ring
      _ < 2^3413*E^32*A^32 := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos ap)
      _ = _ := by ring
  intro large
  exact cost.trans_le ((Nat.mul_le_mul_right A (u large).le).trans_eq (by ring))

#print axioms match_concentration_joint
end ErdosWoods.Three
