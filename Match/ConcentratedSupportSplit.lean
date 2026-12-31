import Match.ConcentratedSupportBound

/-!
# Both signs of a square centre quotient occur on each endpoint

For V=z² each smaller endpoint n divides (z−1)(z+1).
Writing n=A b and z±1=A c, the gap identity shows A divides
one of 2s b ± 4c. Their strict positivity gives A < 4s b.
The complementary factor b divides the opposite neighbour of z.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison.Orders Real
namespace ConcentratedSupport

variable {x y z n s : ℕ}

private theorem root_small (lo : 1000≤x) (large : 1155≤s)
    (eq : 2*z^2 = 2+s*x*(x+2)) : 2*(z+1)<s*x := by
  have pos : 1≤z := by by_contra! bad;rw [show z=0 by omega] at eq;omega
  have sz : z^2 ≤ s*x^2 := by
    have h := Nat.mul_le_mul_left (s*x) (show 4≤x by omega)
    have m : 1≤s*x := Nat.mul_pos (by omega) (by omega)
    linarith only [eq,h,m]
  have big := Nat.mul_lt_mul_of_pos_right (show 16<s by omega) (by positivity : 0<s*x^2)
  by_contra! bad
  have le : s*x≤4*z := by omega
  linarith only [Nat.pow_le_pow_left le 2,sz,big]

private theorem carry {A b c : ℕ} (low : 2*c<s*b)
    (e : (A*(2*c^2)+4*c = A*(s*b^2)+2*s*b) ∨
         (A*(2*c^2) = A*(s*b^2)+2*s*b+4*c) ∨
         (A*(2*c^2)+4*c+2*s*b = A*(s*b^2)) ∨
         (A*(2*c^2)+2*s*b = A*(s*b^2)+4*c)) :
    A<4*s*b := by
  have lo : 4*c<2*s*b := by linarith only [low]
  have step {i j : ℕ} (lt : A*i<A*j) : A*i+A≤A*j := by
    have g : i<j := Nat.lt_of_mul_lt_mul_left lt
    simpa only [mul_add,mul_one] using Nat.mul_le_mul_left A (show i+1≤j from g)
  rcases e with e|e|e|e
  · have h := step (by omega : A*(s*b^2)<A*(2*c^2))
    linarith only [e,h,lo,Nat.zero_le c]
  · have h := step (by omega : A*(s*b^2)<A*(2*c^2))
    linarith only [e,h,lo]
  · have h := step (by omega : A*(2*c^2)<A*(s*b^2))
    linarith only [e,h,lo]
  have h := step (by omega : A*(2*c^2)<A*(s*b^2))
  linarith only [e,h,lo,Nat.zero_le c]

theorem side_split (lo : 1000≤x) (large : 1155≤s)
    (eq : 2*z^2 = 2+s*x*(x+2)) (endpt : n=x ∨ n=x+2)
    {u v : ℕ} (sign : (u=z-1 ∧ v=z+1) ∨ (u=z+1 ∧ v=z-1))
    (dv : n∣u*v) : n < 4*s*(n.gcd v)^2 := by
  have np : 0<n := by omega
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at eq;omega
  obtain ⟨A,b,au,bv,ab⟩ := Nat.dvd_mul.mp dv
  obtain ⟨c,ac⟩ := au
  have ap := Nat.pos_of_mul_pos_right (ab.symm ▸ np : 0<A*b)
  have bp := Nat.pos_of_mul_pos_left (ab.symm ▸ np : 0<A*b)
  have low : 2*c<s*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    have t := root_small lo large eq
    have h := Nat.mul_le_mul_left s (show x≤n by omega)
    rw [←ab] at h
    have upper : A*c≤z+1 := by omega
    linarith only [t,h,upper]
  have budget : A<4*s*b := by
    apply carry low
    rcases endpt with en|en <;> rcases sign with h|h
    · left
      apply Nat.eq_of_mul_eq_mul_left ap
      rw [show z=A*c+1 by omega,show x=A*b by omega] at eq
      linarith only [eq]
    · right;left
      apply Nat.eq_of_mul_eq_mul_left ap
      have k : 2*(A*c)^2+2=2*z^2+4*(A*c) := by rw [show A*c=z+1 by omega];ring
      rw [show x=A*b by omega] at eq
      linarith only [eq,k]
    · right;right;left
      apply Nat.eq_of_mul_eq_mul_left ap
      rw [show z=A*c+1 by omega] at eq
      have h := congrArg (fun m => s*m^2) (show x+2=A*b by omega)
      linarith only [eq,h,congrArg (fun m => s*m) (show x+2=A*b by omega)]
    right;right;right
    apply Nat.eq_of_mul_eq_mul_left ap
    have h := congrArg (fun m => s*m^2) (show x+2=A*b by omega)
    have k : 2*(A*c)^2+2=2*z^2+4*(A*c) := by rw [show A*c=z+1 by omega];ring
    linarith only [eq,h,k,congrArg (fun m => s*m) (show x+2=A*b by omega)]
  have bd : b ∣ n.gcd v := Nat.dvd_gcd (ab ▸ dvd_mul_left b A) bv
  have bl := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ np) bd
  calc
    _ = A*b := ab.symm
    _ < (4*s*b)*b := Nat.mul_lt_mul_of_pos_right budget bp
    _ = 4*s*b^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bl 2)


theorem split_orders (lt : x<y) (l : x∣y) (r : x+2∣y+2)
    (form : y+1=(x+1)*z^2) (endpt : n=x ∨ n=x+2) : n∣(z-1)*(z+1) := by
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at form;norm_num at form
  have e : (x+1)*((z-1)*(z+1))=y-x := by
    have t := congrArg (fun u => (x+1)*u*(z+1)) (show z-1+1=z by omega)
    linarith only [form,t,Nat.sub_add_cancel lt.le]
  have co : n.Coprime (x+1) := by
    rcases endpt with rfl|rfl
    · simp
    change (x+1+1).Coprime (x+1)
    simp
  apply co.dvd_of_dvd_mul_left
  rw [e]
  rcases endpt with rfl|rfl
  · exact Nat.dvd_sub l (dvd_refl _)
  simpa using Nat.dvd_sub r (dvd_refl (x+2))

theorem split_gap (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (form : y+1=(x+1)*z^2) (endpt : n=x ∨ n=x+2) :
    n < 4*s*(n.gcd (z-1))^2 ∧ n < 4*s*(n.gcd (z+1))^2 := by
  obtain ⟨st,lo⟩ := gap_floor lt same div gap
  have eq : 2*z^2 = 2+s*x*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [form,Nat.sub_add_cancel lt.le,gap]
  have d := split_orders lt (div 0 (by decide)) (div 2 (by decide)) form endpt
  exact ⟨side_split st lo eq endpt (.inr ⟨rfl,rfl⟩) (by rwa [mul_comm]),
    side_split st lo eq endpt (.inl ⟨rfl,rfl⟩) d⟩

end ConcentratedSupport
open ConcentratedSupport

/-- At each smaller endpoint the two factors from the neighbours
of the square root of the centre quotient are individually large. -/
theorem square_quotient_split {x y z n : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (form : y+1=(x+1)*z^2) (endpt : n=x ∨ n=x+2) :
    x+1 < 2^85*(n.gcd (z-1))^5 ∧ x+1 < 2^85*(n.gcd (z+1))^5 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at l
    omega)
  have st := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  have mul := (FinePair.excess_multiplier lt same div gap).2
  have height := match_height same
  have cost (g : ℕ) (bd : n<4*s*g^2) : x+1 < 2^85*g^5 := by
    have gp : 0<g := by by_contra! bad;rw [show g=0 by omega] at bd;norm_num at bd
    have bound : x+1<2^3*s*g^2 := by
      rw [show 2^3*s*g^2=2*(4*s*g^2) by ring]
      omega
    have key := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
      (show (x:ℝ)+1<2^3*s*(g:ℝ)^2 by exact_mod_cast bound)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow] at key
    have e : (x:ℝ)+1 < 2^85*(g:ℝ)^5 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      norm_num only [Nat.cast_ofNat] at key ⊢
      linarith only [mul,key,height,log_centre_nonneg x,log_two_gt_d9]
    exact_mod_cast e
  exact (split_gap lt same div gap form endpt).imp (cost _) (cost _)

/-- No single prime power accounts for either endpoint up to a
cofactor smaller than X^(1/5)/2^18 when the centre quotient is square. -/
theorem square_quotient_endpoint_cofactor {x y z n m q a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (form : y+1=(x+1)*z^2) (endpt : n=x ∨ n=x+2)
    (pr : q.Prime) (shape : n=m*q^a) : x+1 < 2^90*m^5 := by
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at form;norm_num at form
  have mp : 0<m := by
    have hx : 0<x := Nat.pos_of_ne_zero (by
      intro e
      have l : x∣y := div 0 (by decide)
      rw [e,zero_dvd_iff] at l
      omega)
    exact Nat.pos_of_mul_pos_right (by omega : 0<m*q^a)
  have split (u : ℕ) : ∃ b : ℕ, q^b∣u ∧ n.gcd u ≤ m*q^b := by
    obtain ⟨b,_,e⟩ := (Nat.dvd_prime_pow pr).mp (Nat.gcd_dvd_left (q^a) u)
    refine ⟨b,e ▸ Nat.gcd_dvd_right (q^a) u,?_⟩
    rw [←e,←Nat.gcd_mul_left,←shape]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (show 0<n by rw [shape];exact Nat.mul_pos mp (Nat.pow_pos pr.pos)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left n u) ((Nat.gcd_dvd_right n u).trans (dvd_mul_left _ _)))
  obtain ⟨b,db,eb⟩ := split (z-1)
  obtain ⟨c,dc,ec⟩ := split (z+1)
  have two : q^(min b c)∣2 := by
    have e := (pow_dvd_pow q (min_le_left b c)).trans db
    have f := (pow_dvd_pow q (min_le_right b c)).trans dc
    exact (show z+1-(z-1)=2 by omega) ▸ Nat.dvd_sub f e
  have hi := Nat.le_of_dvd (by decide : 0<2) two
  have cost {g : ℕ} (small : g≤m*q^(min b c)) : 2^85*g^5≤2^90*m^5 := by
    calc
      _ ≤ 2^85*(m*2)^5 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (small.trans (Nat.mul_le_mul_left _ hi)) _)
      _ = _ := by ring
  obtain ⟨left,right⟩ := square_quotient_split lt same div form endpt
  rcases le_total b c with e|e
  · exact left.trans_le (cost (by rwa [min_eq_left e]))
  exact right.trans_le (cost (by rwa [min_eq_right e]))

#print axioms square_quotient_endpoint_cofactor
#print axioms ConcentratedSupport.split_gap
#print axioms square_quotient_split
end ErdosWoods.Three
