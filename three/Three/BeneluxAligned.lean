import Three.BeneluxTightOrdinary
import Three.BeneluxTightComparison

/-!
# The common reverse bound of 44 for aligned triples

For each of the forward powers 2, 3, 7 retain the full extra factor
in the two-way gcd comparison. The common power is 87·131·307.
When the starts agree modulo four, the even gap forces one of the
endpoints to be twice an odd number at both starts. Its extra factor
yields a distinct height bound according to the forward power there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 41000000
namespace ErdosWoods.Three.Benelux.Aligned

private theorem term {x y i e w R : ℕ} (scale : (e*44-1)*w = 3498879)
    (cost : R*(x+i)^(e-1)*(y+i)^43 ≤ ((x+i).gcd (y+i))^(e*44-1)) :
    x^((e-1)*w)*y^(43*w)*R^w ≤ ((x+i).gcd (y+i))^3498879 := by
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow,←scale,pow_mul _ (e*44-1)]
  apply Nat.pow_le_pow_left
  rw [mul_comm _ R,←mul_assoc]
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)) cost

/-- Keep any three lower bounds on the residuals, without assuming parity. -/
theorem joint {x y i j k R S T : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a : R*(x+i)^1*(y+i)^43 ≤ ((x+i).gcd (y+i))^87)
    (b : S*(x+j)^2*(y+j)^43 ≤ ((x+j).gcd (y+j))^131)
    (c : T*(x+k)^6*(y+k)^43 ≤ ((x+k).gcd (y+k))^307) :
    x^162017*(R^40217*S^26709*T^11397) < 2^3498879*y^130990 := by
  have u := term (e:=2) (w:=40217) (by decide) a
  have v := term (e:=3) (w:=26709) (by decide) b
  have z := term (e:=7) (w:=11397) (by decide) c
  have total := Nat.pow_lt_pow_left (Tight.product hx lt hi hj hk ij jk ik)
    (by decide : 3498879 ≠ 0)
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) (n:=3367889))).mp
  calc
    _ = x^40217*y^1729331*R^40217 * (x^53418*y^1148487*S^26709) *
        (x^68382*y^490071*T^11397) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul u v) z
    _ = _ := by rw [←mul_pow,←mul_pow]
    _ < (2*y)^3498879 := total
    _ = _ := by rw [mul_pow,mul_assoc (2^_),←pow_add]

/-- Translate a residual gain into a height bound using the two quotient estimates. -/
theorem cutoff {x y d h B : ℕ} (hy : 0 < y) (pos : 0 < B)
    (trade : x^162017*B^d < B^3498879*y^130990)
    (slope : y^9 ≤ B^10*x^11)
    (budget : 11*3498879+10*162017 ≤ 11*d+17263*h) : y < B^h := by
  have t := Nat.pow_lt_pow_left trade (by decide : 11 ≠ 0)
  have b := Nat.pow_le_pow_left slope 162017
  apply (Nat.pow_lt_pow_iff_left (by decide : 17263 ≠ 0)).mp
  apply (Nat.mul_lt_mul_left (show 0 < B^(d*11)*y^(130990*11) by positivity)).mp
  calc
    _ = (y^9)^162017*(B^d)^11 := by
      rw [←pow_mul,←pow_mul,mul_comm _ (B^_),mul_assoc,←pow_add]
    _ ≤ (B^10*x^11)^162017*(B^d)^11 := Nat.mul_le_mul_right _ b
    _ = B^(10*162017)*(x^162017*B^d)^11 := by
      rw [mul_pow,mul_pow (x^162017),←pow_mul,Nat.pow_right_comm x,mul_assoc]
    _ < B^(10*162017)*(B^3498879*y^130990)^11 := Nat.mul_lt_mul_of_pos_left t (by positivity)
    _ = B^(11*3498879+10*162017)*y^(130990*11) := by
      rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
    _ ≤ B^(11*d+17263*h)*y^(130990*11) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos budget)
    _ = _ := by
      rw [pow_add,mul_comm 11 d,mul_comm 17263 h,pow_mul B h, mul_right_comm]

/-- Both entries at position i are exactly divisible by two. -/
def once (x y i : ℕ) : Prop :=
  2 ∣ x+i ∧ ¬4 ∣ x+i ∧ 2 ∣ y+i ∧ ¬4 ∣ y+i

private theorem price {x y i e : ℕ} (hx : 0 < x) (pe : 0 < e)
    (cap : y+i ∣ (x+i)^e) (back : x+i ∣ (y+i)^44) :
    1*(x+i)^(e-1)*(y+i)^43 ≤ ((x+i).gcd (y+i))^(e*44-1) := by
  rw [one_mul]
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
    (joint_power pe (by decide) cap back)

/-- The gain has size 43/87, 86/131 or 258/307 of one bit according
to the position that is exactly divisible by two. -/
theorem endpoint {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    (once x y i → y < 2^1222) ∧ (once x y j → y < 2^860) ∧
    (once x y k → y < 2^450) := by
  rcases Tight.uniform_height hx lt hi hj ij sq cube with small|slope
  · exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
  obtain ⟨a,b,c⟩ := back
  have f := price hx (by decide) sq a
  have g := price hx (by decide) cube b
  have h := price hx (by decide) seven c
  refine ⟨?_,?_,?_⟩
  · intro ev
    have q := Tight.even_gain (by omega : 0 < x+i) (by decide) (by decide) ev sq a
    have t := joint hx lt hi hj hk ij jk ik q g h
    rw [one_pow,one_pow,mul_one,mul_one,←pow_mul] at t
    exact cutoff (hx.trans lt) (by decide) t slope (by decide)
  · intro ev
    have q := Tight.even_gain (by omega : 0 < x+j) (by decide) (by decide) ev cube b
    have t := joint hx lt hi hj hk ij jk ik f q h
    rw [one_pow,one_pow,one_mul,mul_one,←pow_mul] at t
    exact cutoff (hx.trans lt) (by decide) t slope (by decide)
  · intro ev
    have q := Tight.even_gain (by omega : 0 < x+k) (by decide) (by decide) ev seven c
    have t := joint hx lt hi hj hk ij jk ik f g q
    rw [one_pow,one_pow,one_mul,one_mul,←pow_mul] at t
    exact cutoff (hx.trans lt) (by decide) t slope (by decide)

theorem ceiling_44 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44)
    (aligned : x%8 = y%8) : y < 2^1222 := by
  have even := (Tight.gap_44 hx lt same hi hj hk ij jk ik sq cube seven back).1
  obtain ⟨f,g,h⟩ := endpoint hx lt hi hj hk ij jk ik sq cube seven back
  have hit : once x y i ∨ once x y j ∨ once x y k := by
    unfold once
    omega
  rcases hit with t|t|t
  · exact f t
  · exact (g t).trans (by decide)
  · exact (h t).trans (by decide)

#print axioms joint
#print axioms endpoint
#print axioms ceiling_44
end ErdosWoods.Three.Benelux.Aligned
