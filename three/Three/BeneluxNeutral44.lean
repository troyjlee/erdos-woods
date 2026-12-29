import Three.BeneluxAligned

/-!
# Prime powers that occur with the same multiplicity on both sides

A prime power with equal multiplicity consumes a factor of the
residual in the joint gcd identity. Charge all such powers at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 41000000
namespace ErdosWoods.Three.Benelux.Aligned

/-- The product over primes whose positive multiplicity is unchanged. -/
def equalPart (X Y : ℕ) :=
  ∏ p ∈ X.primeFactors.filter (fun p => X.factorization p = Y.factorization p),
    p^(X.factorization p)

private theorem part {X Y e : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (he : e=2 ∨ e=3 ∨ e=7) (f : Y ∣ X^e) (b : X ∣ Y^44) :
    (equalPart X Y)^((e-1)*43) * X^(e-1) * Y^43 ≤ (X.gcd Y)^(e*44-1) := by
  obtain ⟨R,eq⟩ := joint_power (show 0 < e by omega) (by decide) f b
  have pos : 0 < R := Nat.pos_of_dvd_of_pos
    (show R ∣ (X.gcd Y)^(e*44-1) by rw [eq]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ hx))
  let ps := X.primeFactors.filter (fun p => X.factorization p = Y.factorization p)
  have charge (p : ℕ) (hp : p ∈ ps) :
      X.factorization p*((e-1)*43) = R.factorization p := by
    have h := congrArg (fun m : ℕ => m.factorization p) eq
    simp only [Nat.factorization_mul (show X^(e-1)*Y^43 ≠ 0 by positivity) pos.ne',
      Nat.factorization_mul (show X^(e-1) ≠ 0 by positivity) (show Y^43 ≠ 0 by positivity),
      Nat.factorization_pow,Nat.factorization_gcd hx.ne' hy.ne',Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at h
    have same := (Finset.mem_filter.mp hp).2
    rcases he with rfl|rfl|rfl <;> omega
  have sub : ps ⊆ R.primeFactors := by
    intro p hp
    have hit := (Finset.mem_filter.mp hp).1
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at hit ⊢
    rw [←charge p hp]
    exact Nat.mul_ne_zero hit (by omega)
  have paid : (equalPart X Y)^((e-1)*43) ∣ R := by
    unfold equalPart
    rw [← Finset.prod_pow, Nat.prod_primeFactors_pow_factorization pos.ne']
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [←pow_mul, charge p hp]
  rw [eq, mul_assoc, mul_comm ((equalPart X Y)^_)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd pos paid)

private theorem part_pos {X Y : ℕ} : 0 < equalPart X Y := by
  unfold equalPart
  refine Finset.prod_pos fun p hp => Nat.pow_pos ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem short {x y B : ℕ} (pos : 0 < B)
    (trade : x^162017*B^4100000 < B^3498879*y^130990)
    (slope : y^4 ≤ B^7*x^5) (top : y < B^250) : False := by
  have b := Nat.pow_le_pow_left slope 162017
  have t := Nat.pow_lt_pow_left trade (by decide : 5 ≠ 0)
  have h : (y^4)^162017*(B^4100000)^5 < (y^4)^162017*(B^4100000)^5 := by
    calc
      _ ≤ (B^7*x^5)^162017*(B^4100000)^5 := Nat.mul_le_mul_right _ b
      _ = B^(7*162017)*(x^162017*B^4100000)^5 := by
        rw [mul_pow,mul_pow (x^162017),←pow_mul,Nat.pow_right_comm x,mul_assoc]
      _ < B^(7*162017)*(B^3498879*y^130990)^5 := Nat.mul_lt_mul_of_pos_left t (by positivity)
      _ = B^(7*162017+3498879*5)*(y^648068*y^6882) := by
        rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,←pow_add]
      _ ≤ B^(7*162017+3498879*5)*(y^648068*(B^250)^6882) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top.le _))
      _ = (y^4)^162017*B^(7*162017+3498879*5+250*6882) := by
        rw [←pow_mul,←pow_mul,pow_add _ (7*162017+3498879*5),mul_left_comm]
      _ ≤ _ := by
        rw [←pow_mul B]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  exact lt_irrefl _ h

private theorem power_cost {B a b c : ℕ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (h : B^5 ≤ (a*b*c)^2) :
    B^4100000 ≤ (a^43)^40217*(b^86)^26709*(c^258)^11397 := by
  have q := Nat.pow_le_pow_left h 820000
  rw [←pow_mul,←pow_mul,mul_pow,mul_pow] at q
  rw [←pow_mul,←pow_mul,←pow_mul]
  exact q.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right pa (by decide))
    (Nat.pow_le_pow_right pb (by decide))) (Nat.pow_le_pow_right pc (by decide)))

theorem neutral_bound {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44) :
    equalPart (x+i) (y+i) * equalPart (x+j) (y+j) * equalPart (x+k) (y+k) ≤ 5 := by
  have a := part (by omega) (by omega) (Or.inl rfl) sq back.1
  have b := part (by omega) (by omega) (Or.inr (.inl rfl)) cube back.2.1
  have c := part (by omega) (by omega) (Or.inr (.inr rfl)) seven back.2.2
  have total := joint hx lt hi hj hk ij jk ik a b c
  by_contra! high
  have loss := power_cost part_pos part_pos part_pos
    ((show 2^5 ≤ 6^2 by decide).trans (Nat.pow_le_pow_left high 2))
  have trade := lt_of_le_of_lt (Nat.mul_le_mul_left _ loss) total
  rcases Tight.uniform_height hx lt hi hj ij sq cube with small|slope
  · have tall := (Tight.height hx lt same hi hj hk ij jk ik sq cube seven).1
    exact short (by decide) trade (Tight.square_cube_sharp hx lt tall.le hi hj ij sq cube) small
  have bad := cutoff (h:=0) (hx.trans lt) (by decide) trade slope (by decide)
  omega

#print axioms neutral_bound

private theorem hit_part {X Y p : ℕ} (hp : p ∈ X.primeFactors)
    (h : X.factorization p = Y.factorization p) : p ∣ equalPart X Y := by
  have ne : X.factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff,Nat.support_factorization]
  exact (dvd_pow_self p ne).trans (Finset.dvd_prod_of_mem
    (fun q => q^(X.factorization q)) (Finset.mem_filter.mpr ⟨hp,h⟩))

private theorem odd_after_two {n : ℕ} (h : 2 ∣ n) (o : ¬ 4 ∣ n) :
    n.factorization 2 = 1 := by
  have nn : n ≠ 0 := by omega
  have z := Nat.prime_two.factorization_pos_of_dvd nn h
  have t : ¬ 2 ≤ n.factorization 2 :=
    fun w => o ((Nat.prime_two.pow_dvd_iff_le_factorization nn).mpr w)
  omega

/-- When the starts agree modulo eight, every common odd prime has
different multiplicities in the two corresponding entries. -/
theorem odd_change {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^44 ∧ x+j ∣ (y+j)^44 ∧ x+k ∣ (y+k)^44)
    (aligned : x%8 = y%8) :
    ∀ s < 3, ∀ p ∈ (x+s).primeFactors, p ≠ 2 →
      (x+s).factorization p ≠ (y+s).factorization p := by
  let N := equalPart (x+i) (y+i) * equalPart (x+j) (y+j) * equalPart (x+k) (y+k)
  have top : N ≤ 5 := neutral_bound hx lt same hi hj hk ij jk ik sq cube seven back
  have pos : 0 < N := Nat.mul_pos (Nat.mul_pos part_pos part_pos) part_pos
  have hit (s : ℕ) (hs : s < 3) {p : ℕ} (hp : p ∈ (x+s).primeFactors)
      (eq : (x+s).factorization p = (y+s).factorization p) : p ∣ N := by
    have dvd := hit_part hp eq
    rcases (show s=i ∨ s=j ∨ s=k by omega) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd _) _
    · exact dvd_mul_of_dvd_right dvd _
  have ey := (Tight.gap_44 hx lt same hi hj hk ij jk ik sq cube seven back).1
  obtain ⟨s,hs,u,v,w,z⟩ : ∃ s < 3, 2 ∣ x+s ∧ ¬ 4 ∣ x+s ∧ 2 ∣ y+s ∧ ¬ 4 ∣ y+s := by
    by_cases h : 4 ∣ x
    · exact ⟨2,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega,by omega,by omega⟩
  have dv := hit s hs (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,u,by omega⟩)
    ((odd_after_two u v).trans (odd_after_two w z).symm)
  intro t ht p hp ne eq
  have pp := Nat.prime_of_mem_primeFactors hp
  have cp := Nat.coprime_primes Nat.prime_two pp |>.mpr ne.symm
  have lim := Nat.le_of_dvd pos (cp.mul_dvd_of_dvd_of_dvd dv (hit t ht hp eq))
  have := pp.two_le
  omega

#print axioms odd_change

end ErdosWoods.Three.Benelux.Aligned
