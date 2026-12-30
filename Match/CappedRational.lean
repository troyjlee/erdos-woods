import Match.CappedGcd

/-!
# Rational caps on relative center valuations

If V^b divides X^a, choose h with a ≤ hb ≤ 2a. Write X^h = VB.
Then V^(hb−a) divides gcd(V,B)^a. The retained gcd term accounts
for the entire rounding difference between h and a/b.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three.SquareRate
open Real

private theorem choose_index {a b : ℕ} (bp : 0<b) (lo : 5*b≤a) :
    ∃ h : ℕ, 10≤h ∧ a≤h*b ∧ h*b≤2*a := by
  by_cases t : a ≤ 10*b
  · exact ⟨10,le_rfl,t,by omega⟩
  have high : 10≤a/b := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have l := Nat.div_mul_le_self a b
  have u := Nat.mod_add_div a b
  rw [mul_comm b (a/b)] at u
  have r := Nat.mod_lt a bp
  exact ⟨a/b+1,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩

private theorem surplus {a b h V X B : ℕ} (vp : 0<V)
    (prod : V*B=X^h) (cap : V^b∣X^a) (low : a≤h*b) (hi : h*b≤2*a) :
    V^(h*b-a)∣(V.gcd B)^a := by
  rw [←Nat.pow_gcd_pow]
  apply Nat.dvd_gcd (pow_dvd_pow _ (by omega : h*b-a≤a))
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos vp a)
  rw [←pow_add,Nat.add_sub_of_le low,←mul_pow,prod, Nat.mul_comm h b, pow_mul V,
    ←pow_mul X, Nat.mul_comm h a,pow_mul X]
  exact pow_dvd_pow_of_dvd cap h

theorem rational_cap {x y a b : ℕ}
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (mid : x+1∣y+1) (bp : 0<b) (lo : 5*b≤a)
    (cap : (y+1)^b∣(x+1)^(a+b)) :
    (38134087880*a+42625745960*b:ℝ)*log ((y:ℝ)+1) ≤
      (137167930090*a+42625745960*b:ℝ)*log ((x:ℝ)+1)+1061770668200*a := by
  obtain ⟨h,hh,low,hi⟩ := choose_index bp lo
  obtain ⟨V,mid⟩ := mid
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ (by omega : 0<y+1))
  have c : V^b∣(x+1)^a := by
    rw [mid,mul_pow,Nat.add_comm a b,pow_add] at cap
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) cap
  have d : V∣(x+1)^h := by
    apply (Nat.pow_dvd_pow_iff bp.ne').mp
    rw [←pow_mul]
    exact c.trans (pow_dvd_pow _ low)
  obtain ⟨B,prod⟩ := d
  have bound := full_gcd same mid prod.symm (by omega : 5*(1+1)≤h)
  rw [pow_one] at bound
  have pg : 0<V.gcd B := Nat.gcd_pos_of_pos_left _ vp
  have cmp := Nat.le_of_dvd (by positivity) (surplus vp prod.symm c low hi)
  have z := log_le_log (by positivity) (show (V:ℝ)^(h*b-a) ≤ (V.gcd B:ℝ)^a from
    by exact_mod_cast cmp)
  rw [log_pow,log_pow,Nat.cast_sub low,Nat.cast_mul] at z
  have eq : log ((y:ℝ)+1)=log ((x:ℝ)+1)+log V := by
    rw [←log_mul (by positivity) (by positivity)]
    congr 1
    exact_mod_cast mid
  rw [eq] at bound ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<h by exact_mod_cast (by omega : 0<h))
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) a),z]

#print axioms rational_cap
end ErdosWoods.Three.SquareRate
