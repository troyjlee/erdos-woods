import Three.BeneluxCenterSeven

/-!
# Forward fifth powers at the endpoints of a dividing triple

At the first endpoint, x⁴ has remainder −15x−14 modulo (x+1)(x+2).
At the last, (x+2)⁴ has remainder 15x+16 modulo x(x+1).
The quotient left after a fifth-power divisibility is small enough
to identify it using these remainders.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

private theorem small : ∀ x : Fin 33, 2 ≤ x.val → ∀ a : Fin 44, 2 ≤ a.val →
    let ok := fun n T : ℕ => (T*a.val ∣ 2*n^4 - 2*a.val) ∧
      2*a.val + T*a.val*218 ≤ 2*n^4
    ¬ ok x.val ((x.val+1)*(x.val+2)) ∧ ¬ ok (x.val+2) (x.val*(x.val+1)) := by
  decide +kernel

private theorem rem_eq {a b m u v : ℕ} (eq : a+m*u = b+m*v)
    (ha : a < m) (hb : b < m) : a=b := by
  have f := congrArg (·%m) eq
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f

private theorem bound {n T s a : ℕ} (large : 218 ≤ s)
    (eq : 2*n^4 = 2*a + T*a*s) : T*a*109 ≤ n^4 := by
  have := Nat.mul_le_mul_left (T*a) large
  omega

private theorem right_size {x T s a : ℕ} (hx : 2 ≤ x) (large : 218 ≤ s)
    (le : x^2 ≤ T) (eq : 2*(x+2)^4 = 2*a + T*a*s) :
    109*a ≤ 4*(x+2)^2 := by
  apply Nat.le_of_mul_le_mul_left (c:=x^2) _ (by positivity)
  have h := Nat.pow_le_pow_left (show x+2 ≤ 2*x by omega) 2
  calc
    _ ≤ T*a*109 := by
      rw [mul_comm 109,←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
    _ ≤ (x+2)^4 := bound large eq
    _ = (x+2)^2*(x+2)^2 := by ring
    _ ≤ (2*x)^2*(x+2)^2 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private theorem short {n T a s : ℕ} (eq : 2*n^4=2*a+T*a*s) (large : 218 ≤ s) :
    T*a ∣ 2*n^4 - 2*a ∧ 2*a + T*a*218 ≤ 2*n^4 :=
  ⟨⟨s,by omega⟩,by rw [eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ large) _⟩

private theorem first {x a s : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a) (large : 218 ≤ s)
    (eq : 2*x^4 = 2*a+(x+1)*(x+2)*a*s) : False := by
  have cap : 109*a ≤ x^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=x^2) _ (by positivity)
    have h := bound large eq
    have z := Nat.mul_le_mul_right a (show x^2 ≤ (x+1)*(x+2) by nlinarith)
    linarith only [h,z]
  by_cases low : x ≤ 32
  · have := Nat.pow_le_pow_left low 2
    exact (small ⟨x,by omega⟩ hx ⟨a,by omega⟩ ha).1 (short eq large)
  have gap : 2*a+30*x+28 < (x+1)*(x+2) := by nlinarith [cap]
  have b := rem_eq (a:=2*a+30*x+28) (b:=0) (m:=(x+1)*(x+2))
    (u:=a*s+6*x) (v:=2*x^2+14) (by linarith only [eq]) gap (by positivity)
  omega

private theorem last {x a s : ℕ} (hx : 2 ≤ x) (ha : 2 ≤ a) (large : 218 ≤ s)
    (eq : 2*(x+2)^4 = 2*a+x*(x+1)*a*s) : False := by
  have cap := right_size hx large (by nlinarith) eq
  by_cases low : x ≤ 32
  · have := Nat.pow_le_pow_left (show x+2 ≤ 34 by omega) 2
    exact (small ⟨x,by omega⟩ hx ⟨a,by omega⟩ ha).2 (short eq large)
  have gap : 2*a < x*(x+1) := by nlinarith [cap]
  have b := rem_eq (a:=2*a) (b:=30*x+32) (m:=x*(x+1))
    (u:=a*s) (v:=2*(x^2+7*x+17)) (by linarith only [eq]) gap (by nlinarith)
  have m : a=15*x+16 := by omega
  have n : a*s=2*(x^2+7*x+17) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1))
    linarith only [eq,b]
  have id : a*(225*s)=a*(30*x+178)+4802 := by
    rw [m] at n ⊢
    linarith only [n]
  have dvd : a ∣ 4802 := (Nat.dvd_add_iff_right (dvd_mul_right a (30*x+178))).mpr
    (id ▸ dvd_mul_right a (225*s))
  have := Nat.le_of_dvd (by decide : 0 < 4802) dvd
  have h := Nat.mul_le_mul_left a large
  nlinarith [show x ≤ 320 by omega]

theorem endpoint_ne_power {x y i n : ℕ} (large : 2 < n) (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) (hi : i=0 ∨ i=2) :
    (x+i)^n ≠ y+i := by
  intro eq
  rcases hi with rfl|rfl
  · have sq := (dependent_classification (i:=0) (m:=n) (n:=1) (by omega : 0<x) lt
      (same 0 (by decide)).symm.subset (same 1 (by decide)).symm.subset
      (by decide) (by omega) (by rw [pow_one,eq])).1
    exact centre_ne (m:=2) (n:=1) (by omega) lt same (by decide) (by rw [pow_one,sq])
  have sq := (dependent_classification (i:=1) (m:=n) (n:=1) (by omega : 0<x+1)
    (Nat.succ_lt_succ lt) (same 1 (by decide)).symm.subset (same 2 (by decide)).symm.subset
    (by decide) (by omega) (by rw [pow_one];exact eq)).1
  have b := Nat.pow_lt_pow_right (show 1 < x+2 by omega) large
  change y+2 = (x+2)^2 at sq
  omega

theorem endpoint_five {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ¬ y ∣ x^5 ∧ ¬ y+2 ∣ (x+2)^5 := by
  obtain ⟨s,lo,eq⟩ := dividing_gap hx lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  constructor
  · rintro ⟨a,e⟩
    have ap : 0 < a := Nat.pos_of_mul_pos_left (e ▸ (Nat.pow_pos (by omega : 0 < x)))
    have ha : a ≠ 1 := fun h => endpoint_ne_power (by decide : 2 < 5) hx lt same (.inl rfl) (by simpa [h] using e)
    apply first hx (show 2 ≤ a by omega) lo
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,congrArg (fun t : ℕ => t*a) det]
  rintro ⟨a,e⟩
  have ap : 0 < a := Nat.pos_of_mul_pos_left (e ▸ (Nat.pow_pos (by omega : 0 < x+2)))
  have ha : a ≠ 1 := fun h => endpoint_ne_power (by decide : 2 < 5) hx lt same (.inr rfl) (by simpa [h] using e)
  apply last hx (show 2 ≤ a by omega) lo
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
  linarith only [e,congrArg (fun t : ℕ => t*a) det]

#print axioms endpoint_five
end ErdosWoods.Three.Benelux.Dividing
