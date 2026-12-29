import Three.BeneluxCubeFactor
import Three.BeneluxCubePrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # An integer obstruction for two close cubes -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ErdosWoods.Three.Benelux.Cube
open Finset

private theorem upper (n : ℕ) {a b : ℝ} (ha : 0<a) (lt : a<b)
    (gap : b^3 ≤ a^3+2) :
    0 < aux n (b^3) (a^3) - b/a*aux n (a^3) (b^3) ∧
    (aux n (b^3) (a^3) - b/a*aux n (a^3) (b^3))*(a^3)^n ≤ 2 := by
  obtain ⟨t,h,g,err⟩ := error n ha lt
  have tp := ha.trans h
  have bp := ha.trans lt
  have l := pow_lt_pow_left₀ h ha.le (by decide : 3 ≠ 0)
  have r := pow_lt_pow_left₀ g tp.le (by decide : 3 ≠ 0)
  have cl : 0 < (b^3-t^3)*(t^3-a^3) := mul_pos (by linarith) (by linarith)
  have ch : (b^3-t^3)*(t^3-a^3) ≤ 1 := by
    nlinarith only [sq_nonneg (b^3-t^3-(t^3-a^3)),
      pow_le_pow_left₀ (by linarith : 0 ≤ b^3-a^3) (by linarith : b^3-a^3 ≤ 2) 2]
  have small : (b^3-t^3)*(t^3-a^3)/t^3 * a^3 ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_of_le_one_left (by positivity) ch).trans l.le
  have h0 := sub_pos.mpr lt
  have hh : b*(b-a)*t ≤ 2 := by
    calc
      _ ≤ b*(b-a)*b := by gcongr
      _ ≤ b^3-a^3 := by
        nlinarith only [mul_nonneg h0.le (by positivity : 0 ≤ a*b+a^2)]
      _ ≤ 2 := by linarith
  rw [err,mul_assoc (b*(b-a)*t),←mul_pow]
  have hp : 0 < b^3-t^3 := by linarith
  have hq : 0 < t^3-a^3 := by linarith
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) small)).trans hh⟩

private theorem cube_error {A B a b u v : ℝ} (ha : 0<a) (hb : 0<b)
    (hu : 0<u) (hv : 0<v) (av : u^3=A) (bv : v^3=B)
    (big : b≤a) (lt : A<B) (gap : B≤A+2) (eq : A*a^3+B=B*b^3+A) :
    a < b*(v/u) ∧ (b*(v/u)-a)*A*b^2 ≤ 2 := by
  have ap : 0<A := av ▸ pow_pos hu 3
  let c := b*(v/u)
  have cp : 0<c := by unfold c;positivity
  have id : A*c^3=B*b^3 := by
    dsimp only [c]
    rw [mul_pow,div_pow,av,bv]
    field_simp
  have low : a<c := by
    by_contra! bad
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le bad 3) ap.le
    linarith only [lt,eq,id,e]
  refine ⟨low,?_⟩
  have h := mul_le_mul_of_nonneg_left
    (show b^2 ≤ c^2+c*a+a^2 by
      linarith only [pow_le_pow_left₀ hb.le big 2,sq_nonneg c,mul_pos cp ha])
    (show 0 ≤ (c-a)*A by have := sub_pos.mpr low; positivity)
  linarith only [h,id,eq,gap]

private theorem roots {A B : ℝ} (ha : 0<A) (lt : A<B) :
    ∃ u v : ℝ, 0<u ∧ u<v ∧ u^3=A ∧ v^3=B := by
  have hb := ha.trans lt
  let u := A ^ ((3:ℝ)⁻¹)
  let v := B ^ ((3:ℝ)⁻¹)
  have f : u^3=A := Real.rpow_inv_natCast_pow ha.le (by decide)
  have g : v^3=B := Real.rpow_inv_natCast_pow hb.le (by decide)
  have hp : 0<u := Real.rpow_pos_of_pos ha _
  refine ⟨u,v,hp,?_,f,g⟩
  by_contra! h
  have := pow_le_pow_left₀ (show 0≤v from Real.rpow_nonneg hb.le _) h 3
  linarith

private theorem estimate {A B a b : ℝ} (ap : 0<A) (lt : A<B) (gap : B≤A+2)
    (bp : 0<b) (big : b≤a) (eq : A*a^3+B=B*b^3+A) (n : ℕ) :
    0 < b*aux n B A-a*aux n A B ∧
    (b*aux n B A-a*aux n A B)*A^n*b^2 ≤
      2*b^3+2*(4*B)^n*A^n := by
  obtain ⟨u,v,hu,uv,au,bv⟩ := roots ap lt
  obtain ⟨g,h⟩ := cube_error (bp.trans_le big) bp hu (hu.trans uv) au bv big lt gap eq
  have t := upper n hu uv (by rw [au,bv];exact gap)
  rw [au,bv] at t
  let D := aux n B A - v/u*aux n A B
  let C := b*(v/u)-a
  have dp : 0<D := t.1
  have cp : 0<C := by unfold C;linarith only [g]
  have id : b*aux n B A-a*aux n A B = b*D+C*aux n A B := by
    unfold D C
    ring
  have p := aux_pos n ap (ap.trans lt)
  rw [id]
  refine ⟨by positivity,?_⟩
  have e : D*A^n ≤ 2 := t.2
  have U := mul_le_mul_of_nonneg_left e (show 0≤b^3 by positivity)
  have W := mul_le_mul_of_nonneg_left (aux_bound n ap lt.le)
    (show 0≤C*A^n*b^2 by positivity)
  have H := mul_le_mul_of_nonneg_right h (show 0≤(4*B)^n*A^n by
    have := ap.trans lt;positivity)
  unfold C at W ⊢
  linarith only [U,W,H]

/-- Every solution of the adjacent cube equation satisfies this inequality
at every approximation order n ≥ 3. -/
theorem separation_sharp {A B a b : ℕ} (ap : 0<A) (lt : A<B) (gap : B≤A+2)
    (bp : 0<b) (big : b≤a) (eq : A*a^3+B=B*b^3+A) {n : ℕ} (hn : 3≤n) :
    A^n*b^2 ≤ 2*height n*b^3 + 2*height n*(4*B)^n*A^n := by
  obtain ⟨lo,hi⟩ := estimate (A:=A) (B:=B) (a:=a) (b:=b) (by exact_mod_cast ap)
    (by exact_mod_cast lt) (by exact_mod_cast gap) (by exact_mod_cast bp)
    (by exact_mod_cast big) (by exact_mod_cast eq) n
  obtain ⟨p,hp⟩ := reduced_integral n B A
  obtain ⟨q,hq⟩ := reduced_integral n A B
  have c : scale n * (b*aux n B A - a*aux n A B) = (commonFactor n:ℝ)*((b:ℝ)*p-a*q) := by
    linarith only [congrArg (fun z : ℝ => b*z) hp,congrArg (fun z : ℝ => a*z) hq]
  have e : 0 < (b:ℝ)*p-a*q := pos_of_mul_pos_right
    (c ▸ mul_pos (scale_pos n) lo) (Nat.cast_nonneg _)
  have f : a*q+1 ≤ b*p := Nat.succ_le_of_lt (by exact_mod_cast sub_pos.mp e)
  have unit : 1 ≤ (b:ℝ)*p-a*q := by
    linarith only [show (a:ℝ)*q+1 ≤ b*p by exact_mod_cast f]
  have step : 1 ≤ (height n:ℝ)*(b*aux n B A - a*aux n A B) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < commonFactor n by exact_mod_cast factor_pos n)
    have v := mul_le_mul_of_nonneg_right (height_bound (by omega : 2≤n)) lo.le
    rw [c] at v
    linarith only [v,mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (α:=ℝ) (commonFactor n))]
  have result : (A:ℝ)^n*b^2 ≤
      2*(height n:ℝ)*(b:ℝ)^3+2*(height n:ℝ)*(4*(B:ℝ))^n*(A:ℝ)^n := by
    have r := mul_le_mul_of_nonneg_right step (show 0≤(A:ℝ)^n*b^2 by positivity)
    linarith only [r,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (height n))]
  exact_mod_cast result

/-- Every solution of the adjacent cube equation satisfies this inequality
at every approximation order n ≥ 3. -/
theorem separation {A B a b : ℕ} (ap : 0<A) (lt : A<B) (gap : B≤A+2)
    (bp : 0<b) (big : b≤a) (eq : A*a^3+B=B*b^3+A) {n : ℕ} (hn : 3≤n) :
    A^n*b^2 ≤ 2*12^n*b^3 + 2*(48*B)^n*A^n := by
  have f : height n ≤ 12^n := by
    have r : 3^(n+n/2) ≤ 12^n := by
      apply (Nat.pow_le_pow_right (by decide : 0<3) (show n+n/2≤n*2 by omega)).trans
      rw [mul_comm n 2,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have := Nat.div_le_self (3^(n+n/2)-1) (commonFactor n)
    unfold height
    have u : 0 < 3^(n+n/2) := by positivity
    omega
  have s := separation_sharp ap lt gap bp big eq hn
  rw [show 48*B=12*(4*B) by ring,mul_pow 12]
  linarith only [s,Nat.mul_le_mul_right (b^3) f,
    Nat.mul_le_mul_right ((4*B)^n*A^n) f]

#print axioms separation_sharp
#print axioms separation
end ErdosWoods.Three.Benelux.Cube
