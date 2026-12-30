import Three.BeneluxTenthHeight
import Three.BeneluxTenthReverse

/-! # The center window when the tenth power suffices -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth
open Shared

/-- The complementary factor is congruent to X up to a factor of two. -/
theorem complement {X V B s : ℕ} (high : 1000≤X) (prod : V*B=X^9)
    (v : 2*V=2+s*(X^2-1)) (ne : B≠X) :
    ∃ t : ℕ, 0<t ∧ 2*B=2*X+t*(X^2-1) ∧ X < 256*t^2 := by
  let T := X^2-1
  have g : T+1=X^2 := Nat.sub_add_cancel (by nlinarith)
  have p : 2*X<T := by nlinarith
  have e : X^9=X*(T+1)^4 := by rw [g];ring
  have cp : 2*B ≡ 2*X [MOD T] := by
    have a : T+1 ≡ 1 [MOD T] := by simp [Nat.ModEq]
    have b : 2*V ≡ 2 [MOD T] := by change 2*V=2+s*T at v;rw [v];simp [Nat.ModEq]
    calc
      _ ≡ 2*V*B [MOD T] := (b.mul_right B).symm
      _ = 2*(X*(T+1)^4) := by rw [mul_assoc,prod,e]
      _ ≡ _ [MOD T] := by simpa using ((a.pow 4).mul_left X).mul_left 2
  have gt : 2*X<2*B := by
    by_contra! bad
    rw [Nat.ModEq,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt (bad.trans_lt p)] at cp
    omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' gt.le).mp cp.symm
  have tp : 0<t := by by_contra! h;rw [show t=0 by omega,mul_zero] at ht;omega
  have eq : 2*B=2*X+t*T := by rw [mul_comm t];omega
  exact ⟨t,tp,eq,reverse_height high tp eq (prod ▸ dvd_mul_left _ _)⟩

theorem upper {X Y B t : ℕ} (high : 1000≤X)
    (eh : X<256*t^2) (cap : X^10=Y*B)
    (eq : 2*B=2*X+t*(X^2-1)) : Y^2<1025*X^15 := by
  have xp : 0<X := by omega
  have h : 10000*t*X^2≤20001*B := by
    linarith only [eq,congrArg (fun u : ℕ => t*u)
      (Nat.sub_add_cancel (show 1≤X^2 by nlinarith)),
      Nat.mul_le_mul_left t (show 20001 ≤ X^2 by nlinarith),high]
  have v : X^5 < 1025*B^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (10000^2))
    linarith only [Nat.pow_le_pow_left h 2,
      Nat.mul_lt_mul_of_pos_right eh (show 0<X^4 by positivity),Nat.zero_le (B^2)]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^5))
  have yp : 0<Y := Nat.pos_of_mul_pos_right (cap ▸ (by positivity : 0<X^10))
  calc
    _ < 1025*B^2*Y^2 := Nat.mul_lt_mul_of_pos_right v (by positivity)
    _ = _ := by rw [mul_assoc,←mul_pow,mul_comm B,←cap];ring

theorem center_window {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1∣(x+1)^10) :
    (x+1)^16 < 2^18*s^19 ∧ (x+1)^73 < 2^37*(y+1)^19 ∧
    (y+1)^2 < 1025*(x+1)^15 := by
  obtain ⟨a,b⟩ := center_lower hx lt same l m r gap cap
  refine ⟨a,b,?_⟩
  have high : 1000≤x+1 := by have := dividing_start hx lt same l m r;omega
  obtain ⟨B,e⟩ := cap
  obtain ⟨V,f⟩ := m
  have prod : V*B=(x+1)^9 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    rw [←mul_assoc,←f,←e,←pow_succ']
  have ne : B≠x+1 := by
    rintro rfl
    apply centre_ne hx lt same (m:=9) (n:=1) (.inr (by decide))
    rw [pow_one]
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<x+1)
    rw [←pow_succ];exact e
  have v : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by exact Nat.sub_eq_of_eq_add (by ring)]
    linarith only [f,gap,Nat.sub_add_cancel lt.le]
  obtain ⟨t,_,id,g⟩ := complement high prod v ne
  exact upper high g e id

#print axioms center_window
end ErdosWoods.Three.Benelux.Dividing.Tenth
