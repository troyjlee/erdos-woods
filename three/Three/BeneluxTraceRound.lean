import Three.BeneluxTraceRoot

/-!
# Rounding the weighted binomial sum

Replace each positive power of t by the corresponding trace. Scaling
by the denominator gives an integer, separated from its multiples
by parity (or, at odd leading exponent, by reduction modulo four).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

def approx (z a : ℤ) (s : ℕ) : ℕ → ℕ → ℤ
  | 0,h => Root.integer z h
  | d+1,h => 2*((d:ℤ)+1)*approx z a s d (h+s) +
      num (d+1) * a^(d+1) * Root.integer z h

theorem final_odd {a : ℤ} (sg : a=1 ∨ a= -1) (d : ℕ) : Odd (num d * a^d) := by
  have odd : Odd a := Int.odd_iff.mpr (by omega)
  exact (odd_num _).mul odd.pow

theorem approx_two {z a : ℤ} (ev : 4∣z) (sg : a=1 ∨ a= -1)
    (s d h : ℕ) (hp : 0<h) : approx z a s d h%4=2 := by
  induction d generalizing h with
  | zero => exact trace_parity ev h hp.ne'
  | succ d ih =>
    obtain ⟨k,eq⟩ := final_odd sg (d+1)
    have i := ih (h+s) (by omega)
    have j := trace_parity ev h hp.ne'
    obtain ⟨u,e⟩ := show 2∣approx z a s d (h+s) by omega
    obtain ⟨v,f⟩ := show 4∣Root.integer z h-2 by omega
    rw [approx,eq,e,show Root.integer z h=4*v+2 by omega]
    have m : 4∣2*((d:ℤ)+1)*(2*u)+(2*k+1)*(4*v+2)-2 :=
      ⟨((d:ℤ)+1)*u+(2*k+1)*v+k,by ring⟩
    omega

theorem parity_gap {z a : ℤ} (ev : 4∣z) (sg : a=1 ∨ a= -1)
    (s d h : ℕ) (dp : 0<d) (cases : h=0 ∨ 2≤d) (Y : ℤ) :
    approx z a s d h ≠ (den d:ℤ)*Y := by
  by_cases h0 : h=0
  · subst h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    obtain ⟨k,eq⟩ := final_odd sg (d+1)
    rw [approx,eq,show Root.integer z 0=1 by simp [Root.integer],mul_one,den_next]
    push_cast
    intro e
    have m : 2∣2*((d:ℤ)+1)*(den d:ℤ)*Y-2*((d:ℤ)+1)*approx z a s d (0+s) :=
      ⟨((d:ℤ)+1)*(den d:ℤ)*Y-((d:ℤ)+1)*approx z a s d (0+s),by ring⟩
    omega
  intro eq
  have d4 : 4∣den d := dvd_mul_of_dvd_left (pow_dvd_pow 2 (cases.resolve_left h0)) _
  have m : 4∣ (den d:ℤ)*Y := dvd_mul_of_dvd_left (by exact_mod_cast d4 : (4:ℤ)∣den d) _
  rw [←eq] at m
  have i := approx_two ev sg s d h (by omega)
  omega

theorem abs_sign {a : ℤ} (sg : a=1 ∨ a= -1) : |(a:ℝ)|=1 := by
  rcases sg with rfl|rfl <;> simp

theorem approx_rec (z a : ℤ) (s d h : ℕ) :
    (approx z a s (d+1) h:ℝ)/den (d+1)=
      (approx z a s d (h+s):ℝ)/den d + coef (d+1)*(a:ℝ)^(d+1)*Root.integer z h := by
  have p : 0<(den d:ℝ) := by exact_mod_cast den_pos d
  rw [approx,coef,den_next]
  push_cast
  field_simp

theorem sum_rec {t : ℝ} (tp : 0<t) (a : ℤ) (s d h : ℕ) :
    t^(h+s*(d+1))*partialSum ((a:ℝ)*(t⁻¹)^s) (d+1) =
      t^(h+s+s*d)*partialSum ((a:ℝ)*(t⁻¹)^s) d +
      coef (d+1)*(a:ℝ)^(d+1)*t^h := by
  rw [partialSum,mul_add,show h+s+s*d=h+s*(d+1) by ring]
  congr 1
  rw [pow_add,mul_pow,←pow_mul,inv_pow]
  field_simp

theorem approx_bound {z a : ℤ} {t : ℝ} (e : Root z t) (sg : a=1 ∨ a= -1)
    (s d h : ℕ) :
    |(approx z a s d h:ℝ)/den d-t^(h+s*d)*partialSum ((a:ℝ)*(t⁻¹)^s) d| ≤
      ((d:ℝ)+1)*t⁻¹ := by
  induction d generalizing h with
  | zero => simpa [approx,den,partialSum] using e.close h
  | succ d ih =>
    rw [approx_rec,sum_rec e.pos,add_sub_add_comm,←mul_sub]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_pow,abs_sign sg,one_pow,mul_one]
    have a := mul_le_mul (coef_bound (d+1)) (e.close h) (abs_nonneg _) (by norm_num)
    push_cast
    linarith only [ih (h+s),a]

#print axioms approx_bound
#print axioms parity_gap
end ErdosWoods.Three.Benelux.Vieta.Taylor
