import Three.BeneluxRegularGrowth
import Three.BeneluxScorePrimes

/-! # Endpoint exponents and the lower bound on an even regular center -/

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

theorem of_small_divisor_odd {k : ℕ} (kp : 0<k) {x y V U W D : ℕ} (hx : 0<x) (vp : 1<V)
    (l : y=x*U) (r : y+2=(x+2)*W) (ey : y+1=(x+1)*V)
    (d : (U*W).gcd (x*(x+2)) ∣ D) (lb : 4≤D) (ub : D^(2*k+1)<V^2) :
    (¬y ∣ x^(k+1)) ∧ (¬y+2 ∣ (x+2)^(k+1)) ∧ ¬(y ∣ x^(2*k+1+1) ∧ y+2 ∣ (x+2)^(2*k+1+1)) := by
  have dp : 0<D := by omega
  have j : 2*D^k<V := by
    by_contra! h
    rw [pow_succ' D, mul_comm 2 k, pow_mul] at ub
    linarith only [Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right ((D^k)^2) lb,ub]
  obtain ⟨a,b,c⟩ := compare hx vp l r ey
  have rp : 0<x+2 := by omega
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [l] at h
    have g : U.gcd x ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) W)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (x+2))) d
    have := small (kp) dp g (cancel hx h)
    omega
  · intro h
    rw [r] at h
    have g : W.gcd (x+2) ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) U)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) x)) d
    have := small (kp) dp g (cancel rp h)
    omega
  rintro ⟨h₁,h₂⟩
  rw [l] at h₁
  rw [r] at h₂
  have v : U*W ∣ (x*(x+2))^(2*k+1) := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (cancel hx h₁) (cancel rp h₂)
  exact (Nat.not_le_of_lt ub) (c.trans (small (by omega) dp d v))

theorem sixty_six {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (even : 2∣x+1) :
    60 ∣ x+1 ∧ 2^105<x+1 ∧ (¬y ∣ x^33) ∧ (¬y+2 ∣ (x+2)^33) ∧ ¬(y ∣ x^66 ∧ y+2 ∣ (x+2)^66) := by
  have high := sixty hx lt same left right ex cop rp sp mid gap even
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,rad,div⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left rp 8]
  rcases divisor_height (t:=t) rp sp cop (ex ▸ high) (by rw [←ex];exact e) with a|a
  · rw [a] at div
    obtain ⟨up,wp,co,pr⟩ := Shared.endpoint_support (s:=2*s) hx lt
      (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r
      (by rw [gap];ring)
    have only (p : ℕ) (hp : p.Prime) (d : p∣U*W) : p=7 := by
      have h := Nat.mem_primeFactors.mpr ⟨hp,d,by positivity⟩
      have f : p∣21 := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h).trans (rad.trans div)
      have b := (pr p hp d).2
      rcases hp.dvd_mul.mp (show p∣3*7 from f) with k|k
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp k
        rw [this] at b; omega
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp k
    obtain ⟨p,hp,z⟩ := Nat.exists_prime_and_dvd (by omega : U≠1)
    obtain ⟨q,hq,w⟩ := Nat.exists_prime_and_dvd (by omega : W≠1)
    rw [only p hp (dvd_mul_of_dvd_left z W)] at z
    rw [only q hq (dvd_mul_of_dvd_right w U)] at w
    have := Nat.dvd_gcd z w
    rw [co.gcd_eq_one] at this
    omega
  have lb : 4≤(4*t^2-25).natAbs := by
    by_cases h : -3≤t ∧ t≤3
    · obtain ⟨b,c⟩ := h;interval_cases t <;> decide
    have : 64≤4*t^2 := by rcases (show t≤ -4 ∨ 4≤t by omega) with z|z <;> nlinarith
    omega
  refine ⟨high,by rw [ex];exact a.1,?_⟩
  exact of_small_divisor_odd (by decide : 0<32) hx vp l r mid div lb (by rw [←pow_mul];exact a.2)

#print axioms sixty_six
end ErdosWoods.Three.Benelux.Regular
