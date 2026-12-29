import Three.BeneluxTightComparison
import Three.BeneluxTightValuation

/-!
# Bounding the prime powers in each forward quotient

Use the comparison of the starts before bounding y. This saves
a power of y in the bound for each quotient X^e / Y.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 80000
namespace ErdosWoods.Three.Benelux.Tight

private theorem quotient_size {x y X Y e D q : ℕ} (hy : 0 < y)
    (sy : y ≤ Y) (sx : X ≤ 2*x) (hq : X^e = Y*q) (he : 2 ≤ e)
    (top : y < 2^D) (pair : x^70258 < 2^1413126*y^54326) :
    q^70258 < 2^((70258+1413126)*e+D*(54326*e-70258)) := by
  apply (Nat.mul_lt_mul_right (Nat.pow_pos hy (n:=70258))).mp
  have high : X^70258 < 2^(70258+1413126)*y^54326 := by
    apply (Nat.pow_le_pow_left sx 70258).trans_lt
    rw [mul_pow,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left pair (by positivity)
  calc
    _ ≤ (q*Y)^70258 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sy _)
    _ = (X^70258)^e := by rw [mul_comm q,←hq,Nat.pow_right_comm]
    _ < (2^(70258+1413126)*y^54326)^e := Nat.pow_lt_pow_left high (Nat.ne_of_gt (lt_of_lt_of_le (by decide) he))
    _ = 2^((70258+1413126)*e)*y^(54326*e-70258)*y^70258 := by
      rw [mul_pow,←pow_mul,←pow_mul,mul_assoc,←pow_add,Nat.sub_add_cancel (show 70258 ≤ 54326*e from le_trans (by decide) (Nat.mul_le_mul_left _ he))]
    _ ≤ 2^((70258+1413126)*e)*(2^D)^(54326*e-70258)*y^70258 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top.le _))
    _ = _ := by rw [←pow_mul,←pow_add]

private theorem quotient_bound {x y X Y e D p : ℕ} (hx : 0 < X) (hy : 0 < y)
    (sy : y ≤ Y) (sx : X ≤ 2*x) (eq : Y ∣ X^e) (he : 2 ≤ e)
    (top : y < 2^D) (pair : x^70258 < 2^1413126*y^54326) :
    (p^(e*X.factorization p-Y.factorization p))^70258 <
      2^((70258+1413126)*e+D*(54326*e-70258)) := by
  obtain ⟨q,hq⟩ := eq
  have py := hy.trans_le sy
  have pos : 0 < q := Nat.pos_of_dvd_of_pos
    (show q ∣ X^e by rw [hq]; exact dvd_mul_left _ _) (Nat.pow_pos hx)
  have fact := congrArg (fun z : ℕ => z.factorization p) hq
  simp only [Nat.factorization_mul py.ne' pos.ne',Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.add_apply,smul_eq_mul] at fact
  rw [fact,Nat.add_sub_cancel_left]
  apply (Nat.pow_le_pow_left (Nat.le_of_dvd pos (Nat.ordProj_dvd q p)) 70258).trans_lt
  exact quotient_size hy sy sx hq he top pair

private theorem full {x y X Y e D p m : ℕ} (hx : 0 < X) (hy : 0 < y)
    (sy : y ≤ Y) (sx : X ≤ 2*x) (eq : Y ∣ X^e) (he : e=2 ∨ e=3 ∨ e=7)
    (top : y < 2^D) (pair : x^70258 < 2^1413126*y^54326)
    (res : Residual X Y e) (hp : 2^m ≤ p)
    (choice : (D=804 ∧ m=14) ∨ (D=468 ∧ m=9)) : Y.factorization p = e*X.factorization p := by
  have large : 143 ≤ p := by
    clear * - choice hp
    have : 2^9 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply res.saturated hx (hy.trans_le sy) he large
  by_contra! drop
  obtain ⟨limit,le⟩ := res.down hx (hy.trans_le sy) he drop.le
  have a := (Nat.pow_le_pow_left hp _).trans_lt limit
  rw [←pow_mul] at a
  have lo := lt_of_not_ge (fun bad => a.not_ge (Nat.pow_le_pow_right (by decide) bad))
  have cost := quotient_bound (p:=p) hx hy sy sx eq (by clear * - he; omega) top pair
  have b := (Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _).trans_lt cost
  rw [←pow_mul,←pow_mul] at b
  have hi := lt_of_not_ge (fun bad => b.not_ge (Nat.pow_le_pow_right (by decide) bad))
  clear * - lo hi le drop he choice
  have pos : 0 < Y.factorization p := by omega
  rcases he with rfl|rfl|rfl <;> rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

/-- Every prime at least 512 attains the full ratio in every placement. -/
theorem smooth_512 {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)
    {p : ℕ} (hp : 2^9 ≤ p) :
    (y+i).factorization p = 2*(x+i).factorization p ∧
    (y+j).factorization p = 3*(x+j).factorization p ∧
    (y+k).factorization p = 7*(x+k).factorization p := by
  have top := uniform_ceiling hx lt hi hj hk ij jk ik sq cube seven back
  have size : 2 ≤ x := by
    by_contra! little
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have small := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 3) _)
    omega
  obtain ⟨a,b,c⟩ := residuals hx lt high hi hj hk ij jk ik sq cube seven back
  have pair := comparison hx lt hi hj hk ij jk ik sq cube seven back
  have at_pos {n e : ℕ} (hn : n < 3) (cap : y+n ∣ (x+n)^e) (he : e=2 ∨ e=3 ∨ e=7)
      (res : Residual (x+n) (y+n) e) :
      (y+n).factorization p = e*(x+n).factorization p :=
    full (Nat.add_pos_left hx n) (hx.trans lt) (Nat.le_add_right y n)
      (by clear * - size hn; omega) cap he top pair res hp (.inr ⟨rfl,rfl⟩)
  exact ⟨at_pos hi sq (by decide) a,at_pos hj cube (by decide) b,at_pos hk seven (by decide) c⟩

theorem smooth {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41)
    {p : ℕ} (hp : 2^14 ≤ p ∨ (i+1=j ∨ j+1=i) ∧ 2^9 ≤ p) :
    (y+i).factorization p = 2*(x+i).factorization p ∧
    (y+j).factorization p = 3*(x+j).factorization p ∧
    (y+k).factorization p = 7*(x+k).factorization p := by
  apply smooth_512 hx lt high hi hj hk ij jk ik sq cube seven back
  omega

theorem short_quotients {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    (x+i)^2 < 2^300*(y+i) ∧ (x+j)^3 < 2^695*(y+j) := by
  have size : 2 ≤ x := by
    by_contra! little
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have small := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 3) _)
    omega
  have top := uniform_ceiling hx lt hi hj hk ij jk ik sq cube seven back
  have pair := comparison hx lt hi hj hk ij jk ik sq cube seven back
  have one {n e L : ℕ} (hn : n < 3) (he : 2 ≤ e) (cap : y+n ∣ (x+n)^e)
      (budget : (70258+1413126)*e+468*(54326*e-70258) ≤ L*70258) :
      (x+n)^e < 2^L*(y+n) := by
    obtain ⟨q,hq⟩ := cap
    have bound := quotient_size (hx.trans lt) (Nat.le_add_right y n)
      (show x+n ≤ 2*x by clear * - size hn;omega) hq he top pair
    have small : q < 2^L := by
      apply (Nat.pow_lt_pow_iff_left (by decide : 70258 ≠ 0)).mp
      rw [←pow_mul]
      exact bound.trans_le (Nat.pow_le_pow_right (by decide) budget)
    rw [hq,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right small (Nat.add_pos_left (hx.trans lt) n)
  exact ⟨one hi (by decide) sq (by decide),one hj (by decide) cube (by decide)⟩

#print axioms short_quotients
#print axioms smooth
end ErdosWoods.Three.Benelux.Tight
