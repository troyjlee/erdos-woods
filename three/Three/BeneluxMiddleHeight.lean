import Three.BeneluxFirstProduct

/-!
# A cubic lower bound for the cost of the middle column

Write X,Y for the centres. If X divides Y only after multiplying
by a denominator, the multiplier M for X² | MY measures the
departure from Y being an integral multiple of X². The two
outer gcds put a lower bound on C² M³, where C is the common gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

/-- Resolve the two possible signs in the reduced equation. -/
private theorem sides {B M X z d : ℕ} (mb : M ≤ B)
    (mp : 0 < M) (zp : 0 < z) (dp : 0 < d)
    (large : B^2*M ≤ X)
    (eq : B*M*X + d*M = d*z*X + B*z) :
    z = M ∨ (z = 1 ∧ B = M ∧ X = M^3) := by
  have bp : 0 < B := mp.trans_le mb
  rcases lt_trichotomy (d*z) (B*M) with l|e|g
  · have t := Nat.mul_le_mul_right X (Nat.succ_le_of_lt l)
    have s : z < B*M := (Nat.le_mul_of_pos_left _ dp).trans_lt l
    have q := Nat.mul_lt_mul_of_pos_left s bp
    exfalso
    linarith only [t,eq,q,large,Nat.zero_le (d*M)]
  · left
    have same : d*M = B*z := by rw [e] at eq; omega
    have sq : M^2=z^2 := by
      apply Nat.eq_of_mul_eq_mul_left bp
      calc
        _ = B*M*M := by ring
        _ = d*z*M := by rw [e]
        _ = B*z^2 := by rw [mul_right_comm d z M,same];ring
    exact ((Nat.pow_left_inj (by decide : 2≠0)).mp sq).symm
  · right
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le g.le
    have rp : 0 < r := by omega
    have t : d*M = r*X+B*z := by rw [hr,add_mul] at eq;omega
    have bm : B*M ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_left _ mb
    have weak : B*M+r ≤ r*B^2+1 := by
      have h := Nat.le_mul_of_pos_right (r-1) (by positivity : 0 < B^2)
      have e := congrArg (· * B^2) (Nat.sub_add_cancel (show 1 ≤ r from rp))
      rw [add_mul,one_mul] at e
      omega
    have big : d*M ≤ r*X+M := by
      calc
        _ ≤ (d*z)*M := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ zp)
        _ ≤ (r*B^2+1)*M := by rw [hr];exact Nat.mul_le_mul_right _ weak
        _ = r*(B^2*M)+M := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ large) _
    have lo := Nat.le_mul_of_pos_right B zp
    have bz : B*z=M := by omega
    have be : B=M := by omega
    have ze : z=1 := Nat.eq_of_mul_eq_mul_left bp (by rw [bz,mul_one,be])
    refine ⟨ze,be,?_⟩
    by_contra ne
    have ex : B^2*M < X := lt_of_le_of_ne large (by rw [be,←pow_succ];exact Ne.symm ne)
    have sp := Nat.mul_lt_mul_of_pos_left ex rp
    have w := Nat.mul_le_mul_right M weak
    rw [ze,mul_one] at hr
    rw [hr] at t
    linarith only [t,w,sp,bz]

theorem center_cost_bound_except {X Y M C T : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (mp : 0 < M) (cp : 0 < C) (tp : 0 < T)
    (ex : ¬(Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5))
    (det : T*Y + X*C = C*X^3 + T*X) (dv : X^2 ∣ Y*M) :
    X < C^2 * M^3 := by
  by_contra! small
  obtain ⟨z,eq⟩ := dv
  have zp : 0 < z := Nat.pos_of_mul_pos_left (eq ▸ Nat.mul_pos hy mp : 0 < X^2*z)
  let B := C*M
  have large : B^2*M ≤ X := by unfold B;rw [mul_pow,mul_assoc,←pow_succ];exact small
  have mb : M ≤ B := Nat.le_mul_of_pos_left M cp
  have bp := mp.trans_le mb
  have bx : B ≤ X := (Nat.le_self_pow (by decide : 2 ≠ 0) B).trans
    ((Nat.le_mul_of_pos_right _ mp).trans large)
  have bal : T*z*X+B = B*X^2+T*M := by
    apply Nat.eq_of_mul_eq_mul_left hx
    unfold B
    calc
      _ = T*(X^2*z)+X*C*M := by ring
      _ = (T*Y+X*C)*M := by rw [←eq]; ring
      _ = _ := by rw [det];ring
  have le : B*X ≤ T*z := by
    by_contra! l
    have h := Nat.mul_le_mul_right X (Nat.succ_le_of_lt l)
    linarith only [bal,h,bx,Nat.mul_pos tp mp]
  obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le le
  have r : T*M = B + d*X := by rw [q] at bal;linarith only [bal]
  have dp : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,add_zero] at q
    rw [show d=0 by omega,zero_mul,add_zero] at r
    have z' : z=M*X := Nat.eq_of_mul_eq_mul_left tp (by rw [q,←mul_assoc,r])
    exact ex (.inr (.inl (Nat.eq_of_mul_eq_mul_right mp (by rw [eq,z'];ring))))
  have link : B*M*X+d*M = d*z*X+B*z := by
    have f := congrArg (· * M) q
    have g := congrArg (· * z) r
    linarith only [f,g]
  rcases sides mb mp zp dp large link with e|⟨e,_,ex₀⟩
  · exact ex (.inl (Nat.eq_of_mul_eq_mul_right mp (by rw [eq,e])))
  apply ex
  right; right
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=3) mp)
  rw [←mul_pow,eq,e,ex₀];ring

theorem no_center_exception {X Y : ℕ}
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n) :
    ¬ (Y=X^2 ∨ Y=X^3 ∨ Y^3=X^5) := by
  rintro (h|h|h)
  · exact ind 2 1 (by decide) (by rw [pow_one,h])
  · exact ind 3 1 (by decide) (by rw [pow_one,h])
  · exact ind 5 3 (by decide) h.symm

theorem center_cost_bound {X Y M C T : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (mp : 0 < M) (cp : 0 < C) (tp : 0 < T)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → X^m ≠ Y^n)
    (det : T*Y + X*C = C*X^3 + T*X) (dv : X^2 ∣ Y*M) :
    X < C^2 * M^3 := by
  exact center_cost_bound_except hx hy mp cp tp (no_center_exception ind) det dv

/-- A counterexample cannot have both a small common gap and a
small multiplier making the larger centre divisible by the square
of the smaller. No bound on prime multiplicities is assumed. -/
theorem middle_height {x y M : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (hm : 0 < M) (dv : (x+1)^2 ∣ (y+1)*M) :
    x+1 < commonGap x y ^ 2 * M^3 := by
  let L := low x y * low (x+1) (y+1) * low (x+2) (y+2)
  let T := L * overlap x y
  have lp : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (low_pos hx) (low_pos (by omega))) (low_pos (by omega))
  have tp : 0 < T := Nat.mul_pos lp
    (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hx))
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  have eq : T * (y-x) = x*(x+1)*(x+2)*commonGap x y := by
    unfold T overlap L
    rw [mul_assoc _ ((x.gcd y).gcd _),←determinant_identity,←mul_assoc,
      mul_comm _ (x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2)),mul_mul_mul_comm,
      low_mul,mul_mul_mul_comm,low_mul,low_mul]
  apply center_cost_bound (by omega) (by omega) hm cp tp (fun _ _ => centre_ne hx lt same) _ dv
  rw [show y+1=(y-x)+(x+1) by omega,mul_add T,eq]
  ring

theorem middle_square {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) (sq : (x+1)^2 ∣ y+1) :
    x+1 < commonGap x y ^ 2 := by
  simpa only [one_pow,mul_one] using middle_height hx lt same (M:=1) (by decide) (by simpa)

#print axioms middle_height
#print axioms middle_square

end ErdosWoods.Three.Benelux.Shared
