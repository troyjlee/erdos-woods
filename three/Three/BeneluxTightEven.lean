import Three.BeneluxTightLoss
import Three.BeneluxJoint

/-!
# The ordinary even gap

The quotient of twice the gap by the product of the three gcds is at
least three unless the product is twice the gap or exactly the gap.
In the latter case both endpoints are even and the gap is divisible
by four. One endpoint therefore contributes a spare power of two.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight

theorem ordinary_even {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hxe : 2 ∣ x) (hye : 2 ∣ y) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (sep : i+2=j ∨ j+2=i)
    (ne : x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) ≠ 2*(y-x)) :
    3*((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k)) < 2*y ∨
    (2 ∣ x+i ∧ ¬4 ∣ x+i ∧ 2 ∣ y+i ∧ ¬4 ∣ y+i) ∨
    (2 ∣ x+j ∧ ¬4 ∣ x+j ∧ 2 ∣ y+j ∧ ¬4 ∣ y+j) := by
  rw [reorder hi hj hk ij jk ik]
  let P := x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2)
  have div : P ∣ 2*(y-x) := by simpa only [hye,↓reduceIte] using triple_product_dvd x y
  have four : 4 ∣ P :=
    Nat.mul_dvd_mul (dvd_mul_of_dvd_left (Nat.dvd_gcd hxe hye) _)
      (Nat.dvd_gcd (dvd_add hxe dvd_rfl) (dvd_add hye dvd_rfl))
  obtain ⟨u,hu⟩ := div
  rcases lt_or_ge u 3 with hu'|hu'
  · have eq : P = y-x := by
      change P ≠ 2*(y-x) at ne
      interval_cases u <;> omega
    rw [eq] at four
    right
    omega
  · exact .inl ((Nat.mul_le_mul_right P hu').trans_lt (by rw [mul_comm u,←hu]; omega))

private theorem cancel_two {a b e : ℕ} (odd : ¬4 ∣ 2*b)
    (h : 2*b ∣ (2*a)^e) : b ∣ a^e := by
  have t : b.Coprime 2 := Nat.coprime_comm.mp
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun f => odd (Nat.mul_dvd_mul_left 2 f)))
  rw [mul_pow] at h
  exact (t.pow_right e).dvd_of_dvd_mul_left ((dvd_mul_left b 2).trans h)

theorem even_gain_dvd {X Y e m : ℕ} (he : 0 < e) (hm : 0 < m)
    (even : 2 ∣ X ∧ ¬4 ∣ X ∧ 2 ∣ Y ∧ ¬4 ∣ Y)
    (fwd : Y ∣ X^e) (back : X ∣ Y^m) :
    2^((e-1)*(m-1))*X^(e-1)*Y^(m-1) ∣ (X.gcd Y)^(e*m-1) := by
  rcases even with ⟨⟨a,rfl⟩,ha,⟨b,rfl⟩,hb⟩
  have j := joint_power he hm (cancel_two hb fwd) (cancel_two ha back)
  have index : (e-1)*(m-1)+(e-1)+(m-1) = e*m-1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one,add_mul,mul_add,mul_one,one_mul]
    omega
  rw [Nat.gcd_mul_left, mul_pow, mul_pow, mul_pow]
  convert Nat.mul_dvd_mul_left (2^(e*m-1)) j using 1
  rw [←index,pow_add,pow_add]
  ring

theorem even_gain {X Y e m : ℕ} (hx : 0 < X) (he : 0 < e) (hm : 0 < m)
    (even : 2 ∣ X ∧ ¬4 ∣ X ∧ 2 ∣ Y ∧ ¬4 ∣ Y)
    (fwd : Y ∣ X^e) (back : X ∣ Y^m) :
    2^((e-1)*(m-1))*X^(e-1)*Y^(m-1) ≤ (X.gcd Y)^(e*m-1) :=
  Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ hx))
    (even_gain_dvd he hm even fwd back)

#print axioms ordinary_even
#print axioms even_gain
end ErdosWoods.Three.Benelux.Tight
