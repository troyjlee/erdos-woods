import Match.HighTrade
import Three.BeneluxConcentrationBand

/-!
# When one prime contributes most of the excess

All logarithms here are natural. For 2^n ≤ X < 2^(n+1) we use
three ranges for the gap multiplier s. In the upper two ranges
the spectral height inequality gives a stronger lower bound on E.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Benelux.Concentration Real Comparison.Orders
namespace SinglePrime
variable {n m r s x y p V : ℕ}

def level (n : ℕ) : ℝ := (n:ℝ)*log 2

theorem level_def (n : ℕ) : level n=(n:ℝ)*log 2 := rfl

theorem level_le {a b : ℕ} (h : a≤b) : level a≤level b :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_nonneg (by norm_num))

theorem level_add (a b : ℕ) : level (a+b)=level a+level b := by
  unfold level;push_cast;ring

theorem level_mul (a b : ℕ) : level (a*b)=a*level b := by
  unfold level;push_cast;ring

/-- The first comparison allows a bounded factor outside the specified prime.
The second requires that prime to account for two thirds of log E. -/
def Major (n m : ℕ) (e d : ℝ) : Prop :=
  79*level n + 100*e ≤ 100*level m + 100*d + 99*log 2 ∨
  (99*level n ≤ 100*level m + 99*log 2 ∧ 2*e ≤ 3*d)

theorem heights (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    let E := tenExcess (x+1) (y+1)
    8*log ((x:ℝ)+1) < 1080*log 2 + 13*log E ∧
    log s ≤ 0.332993*log ((x:ℝ)+1) + 32*log 2 + 0.10166*log E ∧
    log s ≤ 0.596992*log ((x:ℝ)+1) + 31*log 2 := by
  let E := tenExcess (x+1) (y+1)
  have ep : 0<E := tenExcess_pos (by omega)
  have mul := (FinePair.excess_multiplier lt same div gap).2
  have h := high_long_height_tight lt same div (tenExcess_cap _ _) ep
  have a := (match_high_mass lt same div).1
  have cost := log_lt_log (by positivity : (0:ℝ)<((x:ℝ)+1)^8)
    (show ((x:ℝ)+1)^8 < 2^1080*(E:ℝ)^13 by exact_mod_cast a)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at cost
  norm_num only [Nat.cast_ofNat] at cost
  exact ⟨cost,by linarith only [h,mul,log_two_gt_d9],
    by linarith only [match_height same,mul,log_two_gt_d9]⟩

private theorem zone {a : ℕ × ℕ} (A : Point a p s V)
    (high : log s ≤ 34*log 2 + level r)
    (low : level n + level r ≤ level m + 85*log 2 + log (value a p)) :
    band n m r a := by
  have sp : 0<s := lt_of_lt_of_le (by decide : 0<2) A.low.le
  have pp : 0<value a p := Nat.pow_pos A.prime.pos
  refine ⟨p,s,V,A,?_,?_⟩
  · have t : (s:ℝ)≤2^(34+r) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,←level_def,level_add]
      exact high
    exact_mod_cast t
  by_cases le : n+r≤m+85
  · rw [Nat.sub_eq_zero_of_le le,pow_zero];exact pp
  have add : level (n+r-(m+85)) + (level m+85*log 2)=level n+level r := by
    rw [←level_add,show (85:ℝ)*log 2=level 85 by rfl,←level_add,←level_add,
      Nat.sub_add_cancel (by omega)]
  have t : (2:ℝ)^(n+r-(m+85)) ≤ (value a p:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,←level_def]
    linarith only [add,low]
  exact_mod_cast t

theorem zones (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (lo : 2^n≤x+1) (hi : x+1<2^(n+1))
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (A : Point (x,y) p s V)
    (dominant : Major n m (log (tenExcess (x+1) (y+1))) (log (value (x,y) p))) :
    band n m (2*n/5) (x,y) ∨ band n m (107*n/250) (x,y) ∨
      band n m (3*n/5) (x,y) := by
  have lower : level n ≤ log ((x:ℝ)+1) := by
    rw [level,←log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast lo)
  have upper : log ((x:ℝ)+1) < level n + log 2 := by
    have u := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
      (show (x:ℝ)+1 < 2^(n+1) by exact_mod_cast hi)
    rw [log_pow,←level_def,level_add] at u
    simpa [level] using u
  obtain ⟨e,a,b⟩ := heights lt same div gap
  have comp : 0≤level n := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have r := level_le (show 5*(2*n/5)≤2*n by omega)
  have r' := level_le (show 2*n≤5*(2*n/5)+4 by omega)
  have t := level_le (show 250*(107*n/250)≤107*n by omega)
  have t' := level_le (show 107*n≤250*(107*n/250)+249 by omega)
  have z := level_le (show 5*(3*n/5)≤3*n by omega)
  have z' := level_le (show 3*n≤5*(3*n/5)+4 by omega)
  simp only [level_add,level_mul,Nat.cast_ofNat] at r r' t t' z z'
  have four : level 4=4*log 2 := rfl
  have rest : level 249=249*log 2 := rfl
  by_cases first : log s≤34*log 2+level (2*n/5)
  · left
    apply zone A first
    rcases dominant with one|⟨two,three⟩
    · linarith only [r,e,one,comp,lower,log_two_gt_d9]
    · linarith only [r,e,two,three,comp,lower,log_two_gt_d9]
  by_cases second : log s≤34*log 2+level (107*n/250)
  · right;left
    apply zone A second
    rcases dominant with one|⟨two,three⟩
    · linarith only [a,upper,t,one,r',four,first,comp,log_two_gt_d9]
    · linarith only [a,upper,t,two,three,r',four,first,comp,log_two_gt_d9]
  right;right
  apply zone A (by linarith only [upper,b,z',four,comp,log_two_gt_d9])
  rcases dominant with one|⟨two,three⟩
  · linarith only [a,upper,z,one,t',rest,second,comp,log_two_gt_d9]
  · linarith only [a,upper,z,two,three,t',rest,second,comp,log_two_gt_d9]

end SinglePrime
end ErdosWoods.Three
