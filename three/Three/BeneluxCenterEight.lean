import Three.BeneluxEightIdentity
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound

/-! # The larger center cannot divide the eighth power of the smaller center -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

private theorem complete {X Y B s : ℤ} (high : 1000≤X) (lo : 74≤s)
    (bp : 1≤B) (five : X^5≠Y) (seven : X^7≠Y)
    (eq : 2*Y=2*X+s*(X^2-1)*X) (div : X^8=Y*B) : False := by
  have xp : 0<X := by omega
  have T : 0<X^2-1 := by nlinarith only [high]
  let t := 2*(X^6+X^4+X^2+1)-s*X*B
  have w : 2*X*B=2+t*(X^2-1) := by
    dsimp [t]
    linarith only [div,congrArg (fun z : ℤ => z*B) eq]
  have tp : 0<t := by
    apply pos_of_mul_pos_left _ T.le
    nlinarith only [w,high,bp]
  let v := t*X-2*B
  have tv : t=2+X*v := by dsimp [v];linarith only [w]
  have vp : 0<v := by
    by_contra! h
    rcases h.eq_or_lt with z|z
    · rw [z,mul_zero,add_zero] at tv
      rw [tv] at w
      apply seven
      have b : B=X := by
        apply mul_left_cancel₀ xp.ne'
        linarith only [w]
      rw [b] at div
      apply mul_left_cancel₀ xp.ne'
      linarith only [div]
    have p := mul_le_mul_of_nonneg_left (show v≤-1 by omega) xp.le
    linarith only [p,high,tp,tv]
  have u : s-2≠2*X^2 := by
    intro e
    apply five
    linarith only [eq,congrArg (fun z : ℤ => z*((X^2-1)*X)) e]
  apply Eight.obstruction high (by omega : 72≤s-2) vp u
  rw [show X*v*(X^2-1)+2*X^2=2*X*B by rw [w,tv];ring]
  linarith only [div,congrArg (fun z : ℤ => z*(2*B)) eq]

/-- A condition on the centers alone. -/
theorem center_eight_of_gap {X Y s : ℕ} (high : 1000≤X) (lo : 74≤s)
    (five : X^5≠Y) (seven : X^7≠Y) (eq : 2*Y=2*X+s*(X^2-1)*X) :
    ¬ Y ∣ X^8 := by
  rintro ⟨B,d⟩
  have bp : 1≤B := Nat.pos_of_mul_pos_left (d ▸ (by positivity : 0<X^8))
  apply complete (X:=(X:ℤ)) (Y:=(Y:ℤ)) (B:=(B:ℤ)) (s:=(s:ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast five) (by exact_mod_cast seven)
    _ (by exact_mod_cast d)
  zify [show 1≤X^2 by nlinarith] at eq
  exact eq

theorem center_eight {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ¬ y+1 ∣ (x+1)^8 := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,large,eq⟩ := dividing_gap_1155 (by omega) lt same l m r
  apply center_eight_of_gap (s:=s) (by omega) (by omega)
  · simpa only [pow_one] using centre_ne hx lt same (m:=5) (n:=1) (by decide)
  · simpa only [pow_one] using centre_ne hx lt same (m:=7) (n:=1) (by decide)
  have z : (x+1)^2-1=x*(x+2) := Nat.sub_eq_of_eq_add (by ring)
  rw [z]
  linarith only [Nat.sub_add_cancel lt.le,eq]

#print axioms center_eight_of_gap
#print axioms center_eight
end ErdosWoods.Three.Benelux.Dividing
