import Three.BeneluxTightBoxes
import Three.BeneluxTightJoin

/-!
# Linking the square and cube quotients

If X is the smaller entry of the square column and the cube column is
d positions away, the quotient of their forward quotients is within
seven of X. Reduction modulo the decreasing factors gives two much
cheaper preliminary tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three.Benelux.Tight

private theorem bounds {X Y Z W K L d : ℕ} (lt : X < Y) (pw : 0 < W)
    (large : 2^47 ≤ K) (sq : X^2=Y*K) (cube : Z^3=W*L) (le : d ≤ 2)
    (gap : X+d=Z ∧ Y+d=W ∨ Z+d=X ∧ W+d=Y) :
    K^2 ≤ 4*L ∧ L/K ≤ X+7 ∧ X ≤ L/K+7 ∧ 8 ≤ L/K := by
  have pk : 0 < K := by omega
  have px : 0 < X := by
    by_contra! bad
    have := Nat.mul_pos (by omega : 0 < Y) pk
    rw [←sq,show X=0 by omega] at this
    omega
  have kx : K < X := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < Y)).mp
    rw [←sq,pow_two]
    exact Nat.mul_lt_mul_of_pos_right lt px
  have lx : K*X ≤ L+6*K ∧ L ≤ K*(X+7) := by
    rcases gap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have p : K*X ≤ L := by
        apply Nat.le_of_mul_le_mul_left _ pw
        calc
          _ = X^2*X + d*K*X := by rw [sq];ring
          _ ≤ (X+d)^3 := by
            nlinarith only [Nat.mul_le_mul_right (d*X) kx.le, Nat.zero_le (d*X^2),
              Nat.zero_le (d^2*X),Nat.zero_le (d^3)]
          _ = _ := cube
      refine ⟨by omega,?_⟩
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Y)
      calc
        _ ≤ (Y+d)*L := Nat.mul_le_mul_right _ (by omega)
        _ = (X+d)^3 := cube.symm
        _ ≤ (X+2)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ X^2*(X+7) := by
          have big : 20 ≤ X := by omega
          nlinarith only [Nat.mul_le_mul_right X big,big]
        _ = _ := by rw [sq,mul_assoc]
    · have p : L ≤ K*(Z+d) := by
        apply Nat.le_of_mul_le_mul_left _ pw
        calc
          _ = Z^3 := cube.symm
          _ ≤ (Z+d)^2*Z := by
            rw [pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
          _ = (W+d)*Z*K := by rw [sq];ring
          _ ≤ W*(K*(Z+d)) := by nlinarith only [Nat.mul_le_mul_right (d*K) (by omega : Z ≤ W)]
      refine ⟨?_,p.trans (Nat.mul_le_mul_left _ (by omega))⟩
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < W+d)
      calc
        _ = (Z+d)^3 := by rw [←mul_assoc,←sq,←pow_succ]
        _ ≤ Z^3+6*(Z+d)^2 := by
          nlinarith only [Nat.mul_le_mul_right ((Z+d)^2) le, Nat.zero_le (Z*d^2),Nat.zero_le (d^3)]
        _ ≤ (W+d)*L+6*(Z+d)^2 := by rw [cube]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by rw [sq];ring
  have near : X ≤ L/K+7 := by
    apply Nat.le_of_mul_le_mul_left _ pk
    nlinarith only [lx.1, Nat.div_add_mod L K, Nat.mod_lt L pk]
  have cost : K^2 ≤ 4*L := by
    have pay := Nat.mul_le_mul_left K (by omega : K+24 ≤ 4*X)
    nlinarith only [pay,lx.1]
  exact ⟨cost,Nat.div_le_of_le_mul lx.2,near,by omega⟩

private theorem square_mod {X d C : ℕ} (h : C ∣ X+d) : X^2 ≡ d^2 [MOD C] := by
  have m : X*(X+d) ≡ 0 [MOD C] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)
  have n : d*(X+d) ≡ 0 [MOD C] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)
  apply Nat.ModEq.add_right_cancel (n.trans m.symm)
  rw [show X^2+d*(X+d)=d^2+X*(X+d) by ring]

private theorem cube_mod {Z d A : ℕ} (h : A ∣ Z+d) : A ∣ Z^3+d^3 := by
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h (3*Z*d))).mpr
  rw [show Z^3+d^3+3*Z*d*(Z+d)=(Z+d)^3 by ring]
  exact h.trans (dvd_pow_self _ (by decide))

private theorem cross {X Y Z W A C K L d : ℕ}
    (ax : A ∣ X) (ay : A ∣ Y) (cz : C ∣ Z) (cw : C ∣ W)
    (sq : X^2=Y*K) (cube : Z^3=W*L)
    (gap : X+d=Z ∧ Y+d=W ∨ Z+d=X ∧ W+d=Y) :
    d*L % A = d^3 % A ∧ (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) := by
  rcases gap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have u := ((Nat.modEq_zero_iff_dvd.mpr ax).add_right d).pow 3
    have v := ((Nat.modEq_zero_iff_dvd.mpr ay).add_right d).mul_right L
    rw [cube,zero_add] at u
    rw [zero_add] at v
    refine ⟨v.symm.trans u,.inr ?_⟩
    have b := square_mod cz
    rw [sq] at b
    have m := Nat.ModEq.refl (d*K) |>.add b.symm
    have n := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left cw K)
    rw [add_mul, add_comm] at n
    exact m.trans n
  · have u := Nat.modEq_zero_iff_dvd.mpr (cube_mod ax)
    rw [cube] at u
    have v := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ay L)
    rw [add_mul] at v
    have t := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (W*L)) (v.trans u.symm)
    have b := ((Nat.modEq_zero_iff_dvd.mpr cz).add_right d).pow 2
    have c := ((Nat.modEq_zero_iff_dvd.mpr cw).add_right d).mul_right K
    rw [sq,zero_add] at b
    rw [zero_add] at c
    exact ⟨t,.inl (c.symm.trans b)⟩

private theorem apart {A C r t X Z d : ℕ} (px : 0 < X)
    (ar : A ∣ r) (ct : C ∣ t) (hit : A*r ∣ X) (other : C*t ∣ Z)
    (pd : 0 < d) (le : d ≤ 2) (near : X+d=Z ∨ Z+d=X) :
    A.Coprime C := by
  have v := Nat.gcd_dvd_left A C
  have w := Nat.gcd_dvd_right A C
  have u : (A.gcd C)^2 ∣ X := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul v (v.trans ar)).trans hit
  have t' : (A.gcd C)^2 ∣ Z := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul w (w.trans ct)).trans other
  have div : (A.gcd C)^2 ∣ d := by
    rcases near with eq|eq
    · exact (Nat.dvd_add_iff_right u).mpr (eq.symm ▸ t')
    · exact (Nat.dvd_add_iff_right t').mpr (eq.symm ▸ u)
  have bound := (Nat.le_of_dvd pd div).trans le
  have pg := Nat.pos_of_dvd_of_pos (v.trans ((dvd_mul_right A r).trans hit)) px
  show A.gcd C=1
  by_contra h
  have := (Nat.pow_le_pow_left (by omega : 2 ≤ A.gcd C) 2).trans bound
  omega

theorem joint_of {X Y Z W A r D I C t E J d K L : ℕ}
    (px : 0 < X) (lt : X < Y) (pw : 0 < W)
    (left : Form X Y 2 A r D I) (right : Form Z W 3 C t E J)
    (k : K = A*r^2*I) (l : L = C^2*t^3*J)
    (sc : X^2 < 2^300*Y) (cc : Z^3 < 2^695*W)
    (kl : 2^47 ≤ K) (ll : 2^114 ≤ L)
    (small : d=1 ∨ d=2)
    (gap : X+d=Z ∧ Y+d=W ∨ Z+d=X ∧ W+d=Y) :
    Joint A r C d K L X := by
  obtain ⟨a,_,_,ku⟩ := left.square (px.trans lt) sc
  obtain ⟨c,_,_,lu⟩ := right.cube pw cc
  have sq : X^2=Y*K := by simpa only [k,show 2-1=1 from rfl,pow_one] using left.quotient
  have cu : Z^3=W*L := by rw [l]; exact right.quotient
  have cop := apart px left.ar right.ar left.hit right.hit (by omega : 0 < d) (by omega) (by omega)
  obtain ⟨u,v⟩ := cross ((dvd_mul_right _ _).trans left.hit) left.ay
    ((dvd_mul_right _ _).trans right.hit) right.ay sq cu gap
  obtain ⟨cost,low,high,wide⟩ := bounds lt pw kl sq cu (by omega : d ≤ 2) gap
  exact ⟨a,c,small,cop,u,v,cost,low,high,left.hit,kl,k.symm ▸ ku,ll,l.symm ▸ lu,wide⟩

#print axioms joint_of
end ErdosWoods.Three.Benelux.Tight
