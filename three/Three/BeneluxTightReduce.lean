import Three.BeneluxTightCross

/-!
# Reduction of the common reverse 41 case to one joint candidate

Only the two upper bounds on the forward quotients remain as explicit
numerical inputs. The contradiction can be discharged separately by
enumerating the two finite parameter boxes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem joint_of_caps {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)
    (sc : (x+i)^2 < 2^300*(y+i)) (cc : (x+j)^3 < 2^695*(y+j)) :
    ∃ A r D I C t E J d K L : ℕ,
      Form (x+i) (y+i) 2 A r D I ∧ Form (x+j) (y+j) 3 C t E J ∧
      Joint A r C d K L (x+i) ∧ K=A*r^2*I ∧ L=C^2*t^3*J := by
  obtain ⟨high,_,miss,drop,_⟩ := height hx lt same hi hj hk ij jk ik sq cube seven
  obtain ⟨a,b,_⟩ := residuals hx lt high.le hi hj hk ij jk ik sq cube seven back
  obtain ⟨A,r,D,I,u⟩ := form (by omega) (by omega) (by decide) sq back.1 miss a
  obtain ⟨C,t,E,J,v⟩ := form (by omega) (by omega) (by decide) cube back.2.1 drop b
  have low := square_cube_sharp hx lt high.le hi hj ij sq cube
  have kl : 2^47 ≤ A*r^2*I :=
    low_square hx high.le hi low (by simpa only [show 2-1=1 from rfl,pow_one] using u.quotient)
  have ll : 2^114 ≤ C^2*t^3*J := low_cube hx high.le hj low v.quotient
  let d := (i-j)+(j-i)
  refine ⟨A,r,D,I,C,t,E,J,d,_,_,u,v,?_,rfl,rfl⟩
  exact joint_of (by omega) (by omega) (by omega) u v rfl rfl sc cc kl ll
    (by unfold d; omega) (by unfold d; omega)

#print axioms joint_of_caps
end ErdosWoods.Three.Benelux.Tight
