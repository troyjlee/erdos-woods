import Three.BeneluxCenterEndpoints
import Three.BeneluxCenterWindow
import Three.BeneluxFourthClash

/-!
# A valuation ratio exceeding nine in every dividing triple

For odd s the product of the two endpoint quotients cannot divide
the eighth power of x(x+2) if the center divides a ninth power.
For even s the separate endpoint estimates are stronger.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem odd_endpoint_product {x y s U W : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (m : x+1 ∣ y+1) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ¬ U*W ∣ (x*(x+2))^8 := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ :=
    Dividing.center_factors hx lt same ⟨U,l⟩ m ⟨W,r⟩ gap cap
  have ex := no_twenty_five hx lt same ⟨U,l⟩ mid ⟨W,r⟩ gap
  have sub : (x+1)^2-1=x*(x+2) := Nat.sub_eq_of_eq_add (by ring)
  intro dvd
  apply Dividing.Nine.odd_impossible (M:=U*W) high lo tl par prod v w _ _ _
  · rw [sub,show x*(x+2)+1=(x+1)^2 by ring]
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    calc
      _ = (y+1)^2 := by linarith only [p]
      _ = _ := by rw [mid];ring
  · rwa [sub]
  · push_cast
    exact ex

private theorem cancel_ninth {a b k : ℕ} (ha : 0<a) (e : b=a*k) (d : b∣a^9) :
    k∣a^8 := by
  rw [e,pow_succ' a 8] at d
  exact Nat.dvd_of_mul_dvd_mul_left ha d

theorem no_three_ninths {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ¬ (y ∣ x^9 ∧ y+1 ∣ (x+1)^9 ∧ y+2 ∣ (x+2)^9) := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have large := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rintro ⟨a,b,c⟩
  rcases Nat.even_or_odd s with even|odd
  · have j := (ninth_endpoints hx lt same l m r gap even b).2.2
    exact j ⟨a.trans (pow_dvd_pow _ (by decide : 9≤16)),c.trans (pow_dvd_pow _ (by decide : 9≤16))⟩
  obtain ⟨U,u⟩ := l
  obtain ⟨W,w⟩ := r
  apply odd_endpoint_product hx lt same u m w gap (Nat.odd_iff.mp odd) b
  rw [mul_pow]
  exact Nat.mul_dvd_mul (cancel_ninth hx u a) (cancel_ninth (by omega) w c)

theorem dividing_jump_nine {x y : ℕ} (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      9*(x+i).factorization p < (y+i).factorization p := by
  have some : ∃ i < 3, ¬ y+i∣(x+i)^9 := by
    by_contra! all
    exact no_three_ninths lt same div ⟨all 0 (by decide),all 1 (by decide),all 2 (by decide)⟩
  obtain ⟨i,hi,d⟩ := some
  have pos : 0<x+i := by
    by_contra! h
    have bad := div i hi
    rw [show x+i=0 by omega,zero_dvd_iff] at bad
    omega
  exact ⟨i,hi,high_factor pos (by omega) (same i hi) d⟩

#print axioms odd_endpoint_product
#print axioms no_three_ninths
#print axioms dividing_jump_nine
end ErdosWoods.Three.Benelux.Shared
