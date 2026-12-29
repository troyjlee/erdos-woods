import Three.BeneluxQuotCarry
import Three.BeneluxQuotThirty

/-! # An endpoint sixth-power obstruction at arbitrary height -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

private theorem different {n N B : ℕ} (hn : 0 < n)
    (no : ¬N ∣ n^5) (eq : n^6=N*B) : B ≠ n := by
  rintro rfl
  apply no
  refine ⟨1,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [←pow_succ,mul_one,eq]

theorem endpoint_six {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ¬ y ∣ x^6 ∧ ¬ y+2 ∣ (x+2)^6 := by
  obtain ⟨s,lo,gap⟩ := dividing_gap hx lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  obtain ⟨f,g⟩ := endpoint_five hx lt same l m r
  constructor
  · rintro ⟨B,e⟩
    have p : 0 < B := Nat.pos_of_mul_pos_left (e ▸ (Nat.pow_pos (by omega : 0 < x)))
    have a : B ≠ 1 := fun h =>
      endpoint_ne_power (by decide : 2 < 6) hx lt same (.inl rfl) (by simpa [h] using e)
    have n := different (by omega) f e
    have b : 4*x^5=(2+s*((x+1)*(x+2)))*(2*B) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
      linarith only [e,congrArg (fun z => z*B) det]
    have u := sixth_cofactor (X:=(x:ℤ)+1) (h:=1) (B:=B) (s:=s)
      (by omega) (.inl rfl) (by omega) (by omega) (by omega) (by
        rw [show (x:ℤ)+1-1=x by ring,show (x:ℤ)+1+1=x+2 by ring]
        exact_mod_cast b)
    exact thirty_left hx lt same lo gap l (by rw [show 31*x+30=B by omega];exact e)
  · rintro ⟨B,e⟩
    have p : 0 < B := Nat.pos_of_mul_pos_left (e ▸ (Nat.pow_pos (by omega : 0 < x+2)))
    have a : B ≠ 1 := fun h =>
      endpoint_ne_power (by decide : 2 < 6) hx lt same (.inr rfl) (by simpa [h] using e)
    have n := different (by omega) g e
    have b : 4*(x+2)^5=(2+s*((x+1)*x))*(2*B) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
      linarith only [e,congrArg (fun z => z*B) det]
    have u := sixth_cofactor (X:=(x:ℤ)+1) (h:= -1) (B:=B) (s:=s)
      (by omega) (.inr rfl) (by omega) (by omega) (by omega) (by
        rw [show (x:ℤ)+1- -1=x+2 by ring,show (x:ℤ)+1+ -1=x by ring]
        exact_mod_cast b)
    exact thirty_right hx lt same lo gap r (by rw [show 31*x+32=B by omega];exact e)

#print axioms endpoint_six
end ErdosWoods.Three.Benelux.Dividing
