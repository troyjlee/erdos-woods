import Three.BeneluxPairs

/-!
# Simultaneous square multipliers in both directions

For each column the two reduced entries are coprime. Their gcds
with the column gcd therefore consume disjoint factors of it.
The remaining factor contributes to an exact cubic identity.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

/-- The factor of the column gcd left after both directions are charged. -/
def reserve (a b : ℕ) := a.gcd b / (used a b * used b a)

/-- Product of the three least multipliers in the indicated direction. -/
def total (x y : ℕ) := need x y * need (x+1) (y+1) * need (x+2) (y+2)

theorem reverse_coprime {a b : ℕ} (ha : 0 < a) :
    (high a b).Coprime (high b a) := by
  rw [show high b a = low a b by unfold high low; rw [Nat.gcd_comm]]
  exact primitive ha (dvd_refl _)

theorem reserve_split {a b : ℕ} (ha : 0 < a) :
    used a b * used b a * reserve a b = a.gcd b := by
  have cp := Nat.Coprime.of_dvd (Nat.gcd_dvd_left (high a b) (a.gcd b))
    (Nat.gcd_dvd_left (high b a) (b.gcd a)) (reverse_coprime ha)
  apply Nat.mul_div_cancel'
  exact cp.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    (by rw [Nat.gcd_comm a b]; exact Nat.gcd_dvd_right _ _)

theorem reserve_pos {a b : ℕ} (ha : 0 < a) : 0 < reserve a b :=
  Nat.pos_of_mul_pos_left (by rw [reserve_split ha];exact Nat.gcd_pos_of_pos_left _ ha :
    0 < used a b * used b a * reserve a b)

theorem column_identity {a b : ℕ} (ha : 0 < a) :
    a*b*reserve a b = need a b * need b a * (a.gcd b)^3 := by
  have left : a.gcd b * (used b a * need b a) = a := by
    rw [times_used,Nat.gcd_comm,high_mul]
  have right : a.gcd b * (used a b * need a b) = b := by rw [times_used,high_mul]
  calc
    _ = (a.gcd b * (used b a * need b a)) * (a.gcd b * (used a b * need a b)) *
        reserve a b := by rw [left,right]
    _ = need a b * need b a * (a.gcd b)^2 * (used a b * used b a * reserve a b) := by ring
    _ = _ := by rw [reserve_split ha]; ring

theorem both_identity {x y : ℕ} (hx : 0 < x) :
    x*(x+1)*(x+2)*(y*(y+1)*(y+2)) * commonGap x y ^ 3 *
      (reserve x y * reserve (x+1) (y+1) * reserve (x+2) (y+2)) =
    total x y * total y x * ((x.gcd y).gcd ((x+2).gcd (y+2)) * (y-x))^3 := by
  calc
    _ = x*y*reserve x y * ((x+1)*(y+1)*reserve (x+1) (y+1)) *
        ((x+2)*(y+2)*reserve (x+2) (y+2)) * commonGap x y ^ 3 := by ac_rfl
    _ = _ := by
      rw [column_identity hx,column_identity (Nat.succ_pos _),column_identity (by omega),
        ←determinant_identity]
      unfold total
      simp only [mul_pow]
      ac_rfl

#print axioms both_identity

private theorem hits {x y p : ℕ} (hp : p.Prime) (d : p ∣ total x y) :
    ∃ i < 3, p ∣ need (x+i) (y+i) := by
  rcases hp.dvd_mul.mp d with a|b
  · rcases hp.dvd_mul.mp a with a|a
    · exact ⟨0,by decide,a⟩
    exact ⟨1,by decide,a⟩
  exact ⟨2,by decide,b⟩

/-- If the multiples of four occur at the same position, the two
least simultaneous multipliers are relatively prime. -/
theorem total_coprime {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (aligned : x%4 = y%4) : (total x y).Coprime (total y x) := by
  apply Nat.coprime_of_dvd
  intro p hp l r
  obtain ⟨i,hi,di⟩ := hits hp l
  obtain ⟨j,hj,dj⟩ := hits hp r
  by_cases eq : i = j
  · subst j
    have h (a b : ℕ) : need a b ∣ high a b := by rw [←times_used];exact dvd_mul_left _ _
    exact hp.coprime_iff_not_dvd.mp
      ((reverse_coprime (a:=x+i) (b:=y+i) (by omega)).of_dvd_left (di.trans (h _ _)))
      (dj.trans (h _ _))
  have u := di.trans (need_dvd _ _)
  have v := Nat.dvd_of_mem_primeFactors ((same j hj).subset
    (Nat.mem_primeFactors.mpr ⟨hp,dj.trans (need_dvd _ _),by omega⟩))
  have two : p = 2 := by
    have lb := hp.two_le
    rcases lt_or_gt_of_ne eq with h|h
    · have d : p ∣ j-i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub v u
      have := Nat.le_of_dvd (by omega : 0 < j-i) d
      omega
    have d : p ∣ i-j := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub u v
    have := Nat.le_of_dvd (by omega : 0 < i-j) d
    omega
  subst p
  have a := need_four (by omega) (same i hi).symm.subset di
  have b := need_four (by omega) (same j hj).subset dj
  omega

#print axioms total_coprime

private theorem bound {x y t : ℕ} (hx : 0 < x) (lt : x < y) (ht : 0 < t)
    (pay : total x y * total y x ∣ t) :
    x*(x+1)*(x+2) * commonGap x y ^ 3 *
      (reserve x y * reserve (x+1) (y+1) * reserve (x+2) (y+2)) <
    t * ((x.gcd y).gcd ((x+2).gcd (y+2)))^3 := by
  let V := reserve x y * reserve (x+1) (y+1) * reserve (x+2) (y+2)
  let H := (x.gcd y).gcd ((x+2).gcd (y+2))
  have pv : 0 < V := Nat.mul_pos (Nat.mul_pos (reserve_pos hx) (reserve_pos (by omega)))
    (reserve_pos (by omega))
  have pc : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  have yp : (y-x)^3 < y*(y+1)*(y+2) := by
    rw [pow_succ, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega)
      (by omega)) (by omega) (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=(y-x)^3)
  calc
    _ < x*(x+1)*(x+2) * commonGap x y^3 * V * (y*(y+1)*(y+2)) :=
      Nat.mul_lt_mul_of_pos_left yp (by positivity)
    _ = x*(x+1)*(x+2)*(y*(y+1)*(y+2)) * commonGap x y^3 * V := by ac_rfl
    _ = total x y * total y x * (H * (y-x))^3 := both_identity hx
    _ ≤ t * (H * (y-x))^3 := Nat.mul_le_mul_right _ (Nat.le_of_dvd ht pay)
    _ = _ := by rw [mul_pow,mul_assoc]

/-- The product of any admissible multipliers in opposite directions
pays for the smaller triple, all three reserves and the cube of the
common reduced gap, up to the endpoint overlap. -/
theorem both_bound {x y m n : ℕ} (hx : 0 < x) (lt : x < y) (hm : 0 < m) (hn : 0 < n)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (f : ∀ i < 3, y+i ∣ m*(x+i)^2) (r : ∀ i < 3, x+i ∣ n*(y+i)^2) :
    x*(x+1)*(x+2) * commonGap x y ^ 3 *
      (reserve x y * reserve (x+1) (y+1) * reserve (x+2) (y+2)) <
    m*n * ((x.gcd y).gcd ((x+2).gcd (y+2)))^3 :=
  bound hx lt (Nat.mul_pos hm hn) (Nat.mul_dvd_mul
    (pay_all hx (hx.trans lt) (fun i hi => (same i hi).symm.subset) f)
    (pay_all (hx.trans lt) hx (fun i hi => (same i hi).subset) r))

/-- With the same start modulo four, a single multiplier used for
both directions must already satisfy the full bound. -/
theorem shared_bound {x y m : ℕ} (hx : 0 < x) (lt : x < y) (hm : 0 < m)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) (aligned : x%4 = y%4)
    (f : ∀ i < 3, y+i ∣ m*(x+i)^2) (r : ∀ i < 3, x+i ∣ m*(y+i)^2) :
    x*(x+1)*(x+2) * commonGap x y ^ 3 *
      (reserve x y * reserve (x+1) (y+1) * reserve (x+2) (y+2)) <
    m * ((x.gcd y).gcd ((x+2).gcd (y+2)))^3 :=
  bound hx lt hm ((total_coprime hx lt same aligned).mul_dvd_of_dvd_of_dvd
    (pay_all hx (hx.trans lt) (fun i hi => (same i hi).symm.subset) f)
    (pay_all (hx.trans lt) hx (fun i hi => (same i hi).subset) r))

#print axioms both_bound
#print axioms shared_bound

end ErdosWoods.Three.Benelux.Shared
