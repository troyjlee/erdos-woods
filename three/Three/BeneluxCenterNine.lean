import Three.BeneluxCenterEight

/-!
# Applying the center obstruction in the other direction

For X=x+1, Y=y+1, if X² divides Y and Y divides X⁹, then
Y' = X¹⁰/Y divides X⁸. Its multiplier again satisfies the lower
bound needed in the eighth-power calculation.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

private theorem lower_multiplier {X W t : ℕ} (high : 1000≤X)
    (pos : 1<W) (ne : W≠X^2) (w : 2*W=2+t*(X^2-1)) (dv : W∣X^8) :
    74≤t := by
  have sub := Nat.sub_add_cancel (show 1≤X^2 by nlinarith)
  have tp : 1≤t := by
    by_contra! h
    rw [show t=0 by omega,zero_mul] at w;omega
  have f : 2*W+t=2+t*X^2 := by
    linarith only [w,congrArg (fun v : ℕ => t*v) sub]
  have nt : t≠2 := by
    rintro rfl
    omega
  let g := W.gcd (X^2)
  have d : g∣2*W := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have e : g∣t*X^2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have small : g≤t := by
    rcases lt_or_gt_of_ne nt with a|a
    · have := Nat.le_of_dvd (show 0<2*W-t*X^2 by omega) (Nat.dvd_sub d e)
      omega
    have := Nat.le_of_dvd (show 0<t*X^2-2*W by omega) (Nat.dvd_sub e d)
    omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have b : W≤t^4 := by
    have v : W∣(X^2)^4 := by rw [←pow_mul];exact dv
    exact (Nat.le_of_dvd (by positivity : 0<g^4) (gcd_power (by decide) v)).trans
      (Nat.pow_le_pow_left small 4)
  by_contra! h
  have low : 999999 ≤ X^2-1 := by have := Nat.pow_le_pow_left high 2; omega
  have f1 := Nat.mul_le_mul_left t low
  have f2 := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (show t≤73 by omega) 3)
  linarith only [w,f1,f2,b,tp]

private theorem complementary {X V W s : ℕ} (high : 1000≤X) (wp : 1<W)
    (ne : W≠X^2) (v : 2*V=2+s*(X^2-1)) (prod : V*W=X^8) :
    ∃ t : ℕ, 74≤t ∧ 2*W=2+t*(X^2-1) := by
  let T := X^2-1
  have tx : T+1=X^2 := Nat.sub_add_cancel (by nlinarith)
  have e : (T+1)^4=X^8 := by rw [tx,←pow_mul]
  have id : 2*W-2+T*(s*W)=T*(2*T^3+8*T^2+12*T+8) := by
    change 2*V=2+s*T at v
    linarith only [prod,e,congrArg (fun z : ℕ => z*W) v,Nat.sub_add_cancel (by omega : 2≤2*W)]
  have d : T ∣ 2*W-2 := (Nat.dvd_add_iff_left (dvd_mul_right T (s*W))).mpr
    (id ▸ dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := d
  have w : 2*W=2+t*T := by rw [mul_comm t];omega
  exact ⟨t,lower_multiplier high wp ne w ⟨V,prod.symm.trans (mul_comm _ _)⟩,w⟩

theorem center_nine_of_square {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (sq : (x+1)^2 ∣ y+1) :
    ¬ y+1 ∣ (x+1)^9 := by
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have high : 1000≤X := by
    have := dividing_start hx lt same l m r
    unfold X;omega
  have ind (i : ℕ) : X^i≠Y := by
    simpa only [pow_one] using centre_ne hx lt same (m:=i) (n:=1) (.inr (by decide))
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rintro ⟨W,hW⟩
  change X^9=Y*W at hW
  have wp : 1<W := by
    have po : 0<W := Nat.pos_of_mul_pos_left (hW ▸ (by positivity : 0<X^9))
    by_contra! h
    exact ind 9 (by rw [hW,show W=1 by omega,mul_one])
  have trans (i j : ℕ) (a : i+j=9) : W≠X^j := by
    intro e
    apply ind i
    apply Nat.eq_of_mul_eq_mul_right (show 0<X^j by positivity)
    rw [←pow_add,a,hW,e]
  obtain ⟨V,hV⟩ := m
  change Y=X*V at hV
  have prod : V*W=X^8 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [←mul_assoc,←hV,←hW,pow_succ X 8,mul_comm]
  have v : 2*V=2+s*(X^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [show X^2-1=x*(x+2) by unfold X;exact Nat.sub_eq_of_eq_add (by ring)]
    unfold X Y at *
    linarith only [hV,gap,Nat.sub_add_cancel lt.le]
  obtain ⟨t,lo,w⟩ := complementary high wp (trans 7 2 (by decide)) v prod
  have n (i j : ℕ) (z : i+j=9) : X^(j+1)≠X*W := by
    intro e
    exact trans i j z (Nat.eq_of_mul_eq_mul_left xp (by rw [←e,pow_succ',mul_comm]))
  apply center_eight_of_gap (Y:=X*W) high lo (n 5 4 (by decide)) (n 3 6 (by decide))
    (by linarith only [congrArg (fun z : ℕ => z*X) w])
  obtain ⟨d,hd⟩ := sq
  change Y=X^2*d at hd
  refine ⟨d,?_⟩
  apply Nat.eq_of_mul_eq_mul_left xp
  rw [hd] at hW
  linarith only [hW]

#print axioms center_nine_of_square
end ErdosWoods.Three.Benelux.Dividing
