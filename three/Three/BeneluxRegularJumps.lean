import Three.BeneluxRegularSize

/-! # Forced endpoint jumps of regular ninth-power triples -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Regular

private theorem compare {x y V U W : ℕ} (hx : 0<x) (vp : 1<V)
    (l : y=x*U) (r : y+2=(x+2)*W) (ey : y+1=(x+1)*V) :
    V ≤ U ∧ V ≤ 2*W ∧ V^2 ≤ U*W := by
  have m : (x+1)^2=1+x*(x+2) := by ring
  have e : U*W*(x*(x+2))+1=V^2*(x+1)^2 := by
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    calc
      _ = (y+1)^2 := by linarith only [p]
      _ = _ := by rw [ey];ring
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hx
    linarith only [l,ey,vp]
  · apply Nat.le_of_mul_le_mul_left _ (show 0<x+2 by omega)
    linarith only [r,ey,Nat.zero_le (x*V)]
  apply Nat.le_of_mul_le_mul_right _ (show 0<x*(x+2) by positivity)
  rw [m] at e
  linarith only [e,Nat.pow_le_pow_left vp 2]

private theorem cancel {u a k : ℕ} (ha : 0<a) (d : a*u ∣ a^(k+1)) :
    u ∣ a^k := by
  rw [pow_succ'] at d
  exact Nat.dvd_of_mul_dvd_mul_left ha d

private theorem small {z a D k : ℕ} (kp : 0<k) (dp : 0<D) (g : z.gcd a ∣ D)
    (h : z ∣ a^k) : z ≤ D^k :=
  Nat.le_of_dvd (by positivity) ((Dividing.gcd_power kp h).trans (pow_dvd_pow_of_dvd g k))

theorem of_small_divisor {x y V U W D : ℕ} (hx : 0<x) (vp : 1<V)
    (l : y=x*U) (r : y+2=(x+2)*W) (ey : y+1=(x+1)*V)
    (d : (U*W).gcd (x*(x+2)) ∣ D) (lb : 4≤D) (ub : D^15<V^2) :
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16) := by
  have dp : 0<D := by omega
  have j : 2*D^7<V := by
    by_contra! h
    linarith only [Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right (D^14) lb,ub]
  obtain ⟨a,b,c⟩ := compare hx vp l r ey
  have rp : 0<x+2 := by omega
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [l] at h
    have g : U.gcd x ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) W)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (x+2))) d
    have := small (by decide : 0<7) dp g (cancel hx h)
    omega
  · intro h
    rw [r] at h
    have g : W.gcd (x+2) ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) U)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) x)) d
    have := small (by decide : 0<7) dp g (cancel rp h)
    omega
  rintro ⟨h₁,h₂⟩
  rw [l] at h₁
  rw [r] at h₂
  have v : U*W ∣ (x*(x+2))^15 := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (cancel hx h₁) (cancel rp h₂)
  exact (Nat.not_le_of_lt ub) (c.trans (small (by decide) dp d v))

/-- The two smaller endpoints divide the corresponding larger endpoints.
Neither eighth power suffices in the other direction, and at least one
of the sixteenth powers fails. Only the indicated factorizations are
needed, independently of any support conditions. -/
theorem jumps {x y R S s : ℕ} (high : 1000≤x+1) (lt : x<y)
    (left : x ∣ y) (right : x+2 ∣ y+2) (hr : 1<R) (hs : 1<S)
    (cop : R.Coprime S) (ex : x+1=R*S) (ey : y+1=(x+1)*R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) :
    (¬y ∣ x^8) ∧ (¬y+2 ∣ (x+2)^8) ∧ ¬(y ∣ x^16 ∧ y+2 ∣ (x+2)^16) := by
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  have hx : 0<x := by omega
  obtain ⟨t,te,d⟩ := triple hx l r ex ey gap lt
  have id : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1) := by
    have k : (x:ℤ)+1=R*(S:ℤ) := by exact_mod_cast ex
    rw [show (R:ℤ)^2*S^2-1=x*((x:ℤ)+2) by rw [←mul_pow,←k];ring]
    exact te
  let D := (4*t^2-25).natAbs
  obtain ⟨lb,ub⟩ := size hr hs (by omega) cop id
  change 4≤D at lb
  change D^15<R^16 at ub
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left hr 8]
  exact of_small_divisor hx vp l r ey d lb (by rw [←pow_mul];exact ub)

#print axioms jumps
end ErdosWoods.Three.Benelux.Regular
