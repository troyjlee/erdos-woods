import Three.BeneluxTightForm

/-! # Keeping the joint residual in the comparison of the starts -/

set_option autoImplicit false
set_option exponentiation.threshold 1413126
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Tight

private theorem factor {x y i e w R : ℕ}
    (scale : (e*41-1)*w = 1413126)
    (eq : ((x+i).gcd (y+i))^(e*41-1) = (x+i)^(e-1)*(y+i)^40*R) :
    x^((e-1)*w)*y^(40*w)*R^w ≤ ((x+i).gcd (y+i))^1413126 := by
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←scale,pow_mul _ (e*41-1),eq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))) _

private theorem both {x y i j k R S : ℕ} (hx : 0 < x) (_lt : x < y)
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y)
    (a : ((x+i).gcd (y+i))^(2*41-1) = (x+i)^(2-1)*(y+i)^40*R)
    (b : ((x+j).gcd (y+j))^(3*41-1) = (x+j)^(3-1)*(y+j)^40*S)
    (c : Residual (x+k) (y+k) 7) :
    x^70258*y^1358800*(R^17446*S^11583) < 2^1413126*y^1413126 := by
  obtain ⟨T,_,eq⟩ := c
  have pt : 0 < T := Nat.pos_of_dvd_of_pos
    (show T ∣ ((x+k).gcd (y+k))^(7*41-1) by rw [eq]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  have u := factor (e:=2) (w:=17446) (by decide) a
  have v := factor (e:=3) (w:=11583) (by decide) b
  have z := factor (e:=7) (w:=4941) (by decide) eq
  have z' := (Nat.le_mul_of_pos_right _ (Nat.pow_pos pt)).trans z
  have uv := Nat.mul_le_mul u v
  rw [mul_mul_mul_comm,mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at uv
  have h := Nat.mul_le_mul uv z'
  rw [←mul_pow,←mul_pow] at h
  rw [mul_right_comm _ (R^17446*S^11583),mul_mul_mul_comm (x^_) (y^_),←pow_add,←pow_add] at h
  rw [←mul_pow]
  exact h.trans_lt (Nat.pow_lt_pow_left small (by decide))

theorem trade {x y i j k R S : ℕ} (hx : 0 < x) (lt : x < y)
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y)
    (a : ((x+i).gcd (y+i))^(2*41-1) = (x+i)^(2-1)*(y+i)^40*R)
    (b : ((x+j).gcd (y+j))^(3*41-1) = (x+j)^(3-1)*(y+j)^40*S)
    (c : Residual (x+k) (y+k) 7) :
    x^70258*R^17446 < 2^1413126*y^54326 ∧
    x^70258*S^11583 < 2^1413126*y^54326 := by
  have t : x^70258*(R^17446*S^11583) < 2^1413126*y^54326 := by
    apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) (n:=1358800))).mp
    rw [mul_assoc (2^1413126),←pow_add,mul_right_comm]
    exact both hx lt small a b c
  have pr : 0 < R := Nat.pos_of_dvd_of_pos
    (show R ∣ ((x+i).gcd (y+i))^(2*41-1) by rw [a]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  have ps : 0 < S := Nat.pos_of_dvd_of_pos
    (show S ∣ ((x+j).gcd (y+j))^(3*41-1) by rw [b]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos ps))) t,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos pr))) t⟩

#print axioms trade
end ErdosWoods.Three.Benelux.Tight
