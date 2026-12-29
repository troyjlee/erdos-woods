import Three.BeneluxTightCross
import Three.BeneluxTightSmall

/-!
# Reduction of the common reverse 41 case to one joint candidate

The quotient bounds and height comparison give two finite parameter
boxes with residual filters. Their simultaneous enumeration is separate.
-/

set_option autoImplicit false
set_option exponentiation.threshold 17446
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem joint_of_caps {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)
    (sc : (x+i)^2 < 2^300*(y+i)) (cc : (x+j)^3 < 2^695*(y+j))
    (split : y < 2^250 ∨ y^9 ≤ 2^10*x^11) :
    ∃ A r D I C t E J d K L : ℕ,
      Form (x+i) (y+i) 2 A r D I ∧ Form (x+j) (y+j) 3 C t E J ∧
      Joint A r C d K L (x+i) ∧ K=A*r^2*I ∧ L=C^2*t^3*J ∧
      A*I ≤ 16 ∧
      (K*(D*I^40)^4 < 2^340 ∨ (K*(D*I^40)^6 < 2^520 ∧ K < 2^180)) ∧
      C^2*J ≤ 58^2 ∧
      (L*(E^2*J^40)^6 < 2^766 ∨ (L*(E^2*J^40)^9 < 2^1174 ∧ L < 2^400)) := by
  obtain ⟨high,_,miss,drop,_⟩ := height hx lt same hi hj hk ij jk ik sq cube seven
  obtain ⟨a,b,c⟩ := residuals hx lt high.le hi hj hk ij jk ik sq cube seven back
  obtain ⟨A,r,D,I,u,H⟩ := form_exact (by omega) (by omega) (by decide) sq back.1 miss a
  obtain ⟨C,t,E,J,v,N⟩ := form_exact (by omega) (by omega) (by decide) cube back.2.1 drop b
  have low := square_cube_sharp hx lt high.le hi hj ij sq cube
  have kl : 2^47 ≤ A*r^2*I :=
    low_square hx high.le hi low (by simpa only [show 2-1=1 from rfl,pow_one] using u.quotient)
  have ll : 2^114 ≤ C^2*t^3*J := low_cube hx high.le hj low v.quotient
  let d := (i-j)+(j-i)
  let K := A*r^2*I
  let L := C^2*t^3*J
  have h := joint_of (d:=d) (K:=K) (L:=L) (by omega) (by omega) (by omega) u v rfl rfl sc cc kl ll
    (by unfold d; omega) (by unfold d; omega)
  have big : 2 ≤ x := by
    by_contra! little
    have p := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have q := p.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 3) 2)
    omega
  have kk : y*K ≤ (2*x)^2 := by
    calc
      _ ≤ (y+i)*K := Nat.mul_le_mul_right _ (by omega)
      _ = (x+i)^2 := by simpa only [K,show 2-1=1 from rfl,pow_one] using u.quotient.symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have ll' : y*L ≤ (2*x)^3 := by
    calc
      _ ≤ (y+j)*L := Nat.mul_le_mul_right _ (by omega)
      _ = (x+j)^3 := v.quotient.symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  obtain ⟨hR,hS⟩ := trade hx lt (product hx lt hi hj hk ij jk ik) H N c
  simp only [show 2-1=1 from rfl,pow_one] at hR
  have save := filter_square hx (hx.trans lt) (Nat.mul_pos u.pd (Nat.pow_pos u.pi)) hR kk low split
  have save' := filter_cube hx (hx.trans lt) (Nat.mul_pos (Nat.pow_pos v.pd) (Nat.pow_pos v.pi))
    hS ll' low split
  exact ⟨A,r,D,I,C,t,E,J,d,K,L,u,v,h,rfl,rfl,small_square u.split rfl h.ku save,save,
    small_cube v.split rfl h.lu save',save'⟩

#print axioms joint_of_caps
end ErdosWoods.Three.Benelux.Tight
