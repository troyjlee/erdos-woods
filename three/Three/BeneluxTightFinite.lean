import Three.BeneluxTightReduce
import Three.BeneluxTightSmooth
import Three.BeneluxTightDivisors

/-!
# A finite necessary condition for three reverse powers of 41

The statement here uses only natural numbers, divisibility and prime
supports. Each witness can be generated from small bases and divisors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem boxes {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A ≤ 52 ∧ 2 ≤ C ∧ C ≤ 146 ∧
      0 < I ∧ I ≤ 4 ∧ 0 < J ∧ J ≤ 8 ∧
      D ∣ A^39 ∧ E ∣ C^39 ∧ D*I^40 < 2^81 ∧ E^2*J^40 < 2^122 ∧
      K = A*(A^40/D)^2*I ∧ L = C^2*(C^40/E)^3*J ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ 2^47 ≤ K ∧ K < 2^300 ∧ 2^114 ≤ L ∧ L < 2^695 ∧
      8 ≤ L/K ∧ L/K ≤ (x+i)+7 ∧ x+i ≤ L/K+7 ∧ A*(A^40/D) ∣ x+i := by
  have high := (height hx lt same hi hj hk ij jk ik sq cube seven).1
  obtain ⟨sc,cc⟩ := short_quotients hx lt high.le hi hj hk ij jk ik sq cube seven back
  obtain ⟨A,r,D,I,C,t,E,J,d,K,L,u,v,test,ks,ls,_⟩ :=
    joint_of_caps hx lt same hi hj hk ij jk ik sq cube seven back sc cc
      (uniform_height hx lt hi hj ij sq cube)
  obtain ⟨_,_,small,_⟩ := u.square (by omega) sc
  obtain ⟨_,_,other,_⟩ := v.cube (by omega) cc
  have dr : A^40/D = r := by rw [u.split,Nat.mul_div_cancel _ u.pd]
  have et : C^40/E = t := by rw [v.split,Nat.mul_div_cancel _ v.pd]
  refine ⟨A,C,D,E,I,J,d,K,L,u.wide,test.square,v.wide,test.cube,
    u.pi,small,v.pi,other,u.div,v.div,?_,v.residual,?_,?_,test.D,test.cop,test.first,
    test.second,test.close,test.kl,test.ku,test.ll,test.lu,test.wide,test.low,test.high,?_⟩
  · simpa only [show 2-1=1 from rfl,pow_one] using u.residual
  · rwa [dr]
  · rwa [et]
  · rw [dr];exact test.hit

#print axioms boxes
end ErdosWoods.Three.Benelux.Tight
