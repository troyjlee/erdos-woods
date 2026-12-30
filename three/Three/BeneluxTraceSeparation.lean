import Three.BeneluxTraceRound

/-!
# Uniform exclusion at large root

The stride s is one or two. The leading power of the square root
is t^(h+sd), with 0 ≤ h < s. The Taylor remainder and the rounding
error are both bounded by a linear function of d divided by t.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

private theorem adjust {u v b : ℝ} (hu : 0≤u) (hv : 1≤v)
    (h : |u^2-v^2|≤b) : |u-v|≤b := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (show 0<u+v by linarith)] at h
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1≤u+v)) h

private theorem alignment {z a Y : ℤ} {t : ℝ} (e : Root z t) (sg : a=1 ∨ a= -1)
    {s d h : ℕ} (hs : h<s)
    (eq : (Y:ℝ)^2*(1+a*(t⁻¹)^s)=t^(2*(h+s*d))+a*(t⁻¹)^(2*(h+s*d)+s)) :
    |(|Y|:ℤ)-t^(h+s*d)*partialSum ((a:ℝ)*(t⁻¹)^s) d| ≤
      4*((d:ℝ)+1)*t⁻¹ := by
  let x := (a:ℝ)*(t⁻¹)^s
  let w := h+s*d
  have tp := e.pos
  have iv : 0 < t⁻¹ := by positivity
  have il : t⁻¹ ≤ 1 := by linarith only [e.inv_le]
  have px : |x|=(t⁻¹)^s := by
    rw [show x=(a:ℝ)*(t⁻¹)^s from rfl,abs_mul,abs_sign sg,one_mul,abs_of_pos (by positivity)]
  have lx : |x|≤1/2 := by rw [px]; exact (pow_le_of_le_one iv.le il (by omega)).trans e.inv_le
  have xh : 0<1+x := by linarith only [(abs_le.mp lx).1]
  let b := Real.sqrt (1+x)
  have bs : b^2=1+x := Real.sq_sqrt xh.le
  have bp : 0<b := Real.sqrt_pos.mpr xh
  have lb : 1≤2*b := by nlinarith only [(abs_le.mp lx).1,bp,bs]
  have u : |(|Y|:ℤ)*b-t^w|≤t⁻¹ := by
    apply adjust (by positivity) (one_le_pow₀ (by linarith [e.high]))
    rw [mul_pow,bs,Int.cast_abs,sq_abs,←pow_mul,mul_comm w 2]
    change |(Y:ℝ)^2*(1+a*(t⁻¹)^s)-t^(2*(h+s*d))|≤t⁻¹
    rw [eq,add_sub_cancel_left,abs_mul,abs_sign sg,one_mul,abs_of_pos (by positivity)]
    exact pow_le_of_le_one iv.le il (by omega)
  have v : |t^w * (partialSum x d * b - 1)| ≤ (2*d+1)*t⁻¹ := by
    rw [abs_mul,abs_of_pos (by positivity : 0<t^w)]
    apply (mul_le_mul_of_nonneg_left (partial_bound lx d) (by positivity : 0≤t^w)).trans
    rw [px,←pow_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one iv.le il
      (show w+1≤s*(d+1) by dsimp [w];rw [Nat.mul_succ];omega)) (by positivity : 0≤t^w))
    rw [pow_succ,←mul_assoc,←mul_pow,mul_inv_cancel₀ tp.ne',one_pow,one_mul]
  have dist := (abs_sub _ _).trans (add_le_add u v)
  rw [show (↑|Y|:ℝ)*b-t^w - t^w*(partialSum x d*b-1) =
      ((↑|Y|:ℝ)-t^w*partialSum x d)*b by ring,abs_mul,abs_of_pos bp] at dist
  have small := mul_le_mul_of_nonneg_left lb (abs_nonneg ((↑|Y|:ℝ)-t^w*partialSum x d))
  change |(↑|Y|:ℝ)-t^w*partialSum x d| ≤ 4*((d:ℝ)+1)*t⁻¹
  linarith only [small,dist]

theorem separate {z a Y : ℤ} {t : ℝ} (e : Root z t) (ev : 4∣z) (sg : a=1 ∨ a= -1)
    {s d h : ℕ} (hs : h<s) (dp : 0<d) (cases : h=0 ∨ 2≤d)
    (high : 5*((d:ℝ)+1)*den d<t)
    (eq : (Y:ℝ)^2*(1+a*(t⁻¹)^s)=t^(2*(h+s*d))+a*(t⁻¹)^(2*(h+s*d)+s)) : False := by
  have p : 0<(den d:ℝ) := by exact_mod_cast den_pos d
  have u := (abs_sub _ _).trans (add_le_add (approx_bound e sg s d h) (alignment e sg hs eq))
  rw [sub_sub_sub_cancel_right] at u
  have f := mul_le_mul_of_nonneg_left u p.le
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne'] at f
  have k := Int.one_le_abs (sub_ne_zero.mpr (parity_gap ev sg s d h dp cases |Y|))
  have l : (1:ℝ) ≤ |(approx z a s d h:ℝ)-(den d:ℝ)*(↑|Y|:ℝ)| := by exact_mod_cast k
  have tp := e.pos
  have v : (5*((d:ℝ)+1)*den d)*t⁻¹ < 1 := by rw [←div_eq_mul_inv];exact (div_lt_one tp).mpr high
  linarith only [l,f,v]

#print axioms separate
end ErdosWoods.Three.Benelux.Vieta.Taylor
