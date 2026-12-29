import Three.BeneluxThirteen

/-!
# Cubic remainders below 32

For a remainder n in [15,31], the two gcds have product dividing n−8.
They are coprime and each is at least 2. Also n is the negative of a
square modulo 9. The table below checks the remaining possibilities.
The gcds can only be primes or squares of primes. Each specifies the
larger entry up to a cube, leaving a contradiction modulo 7 or 19.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.CubicCaps

private def small (m : ℕ) : Prop := m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 9

private instance (m : ℕ) : Decidable (small m) := by unfold small; infer_instance

private theorem factors :
    ∀ m : Fin 12, small m.val → ∀ d : Fin 12, 2 ≤ d.val → d.val ∣ m.val →
      ∀ q : Fin 12, Nat.Prime q.val → q.val ∣ m.val → q.val ∣ d.val ∧ m.val ∣ q.val^2 := by decide +kernel

/-- If a prime decreases, the gcd m below captures its full power in b.
All remaining primes of b have exponent divisible by three. -/
private theorem split_cube {a b x : ℕ} (ha : 0 < a) (hx : a^3 = b*x)
    (hd : 2 ≤ dropPart a b) (hs : small (meet a b x)) :
    ∃ c, b = meet a b x * c^3 := by
  let m := meet a b x
  have upper : m ≤ 11 := by change small m at hs; unfold small at hs; omega
  have pos : 0 < m := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have mu : m ∣ a.gcd b := Nat.gcd_dvd_left _ _
  have mx : m ∣ x := Nat.gcd_dvd_right _ _
  have md : dropPart a b ∣ m := drop_dvd ha hx
  obtain ⟨c,hc⟩ := mu.trans (Nat.gcd_dvd_right _ _)
  have cp : c.Coprime (m*x) := by
    apply Nat.coprime_of_dvd
    intro q hq qc qm
    have qx : q ∣ x := (hq.dvd_mul.mp qm).elim (fun t => t.trans mx) id
    have qb : q ∣ b := qc.trans (hc.symm ▸ dvd_mul_left c m)
    have qa : q ∣ a := hq.dvd_of_dvd_pow (hx.symm ▸ dvd_mul_of_dvd_left qb x)
    have qd : q ∣ m := Nat.dvd_gcd (Nat.dvd_gcd qa qb) qx
    obtain ⟨hit, sq⟩ := factors ⟨m,by omega⟩ hs
      ⟨_,Nat.lt_succ_of_le ((Nat.le_of_dvd pos md).trans upper)⟩ hd md
      ⟨q,Nat.lt_succ_of_le ((Nat.le_of_dvd pos qd).trans upper)⟩ hq qd
    have qr : q ∣ a / a.gcd b := hit.trans (Nat.gcd_dvd_left _ _)
    have ma : m*q ∣ a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)) ▸ Nat.mul_dvd_mul mu qr
    have mb : m*q ∣ b := hc.symm ▸ Nat.mul_dvd_mul_left m qc
    have mt : m*q ∣ x := by
      have h : m*q ∣ q^3 := by rw [pow_succ];exact Nat.mul_dvd_mul_right sq q
      exact h.trans ((pow_dvd_pow_of_dvd qr 3).trans (quotient_cube ha hx))
    have mul : m*q ∣ m := Nat.dvd_gcd (Nat.dvd_gcd ma mb) mt
    exact hq.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left pos (by simpa using mul))
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one)
    (show c*(m*x) = a^3 by rw [hx, hc]; ring)
  exact ⟨w, hc.trans (congrArg (m * ·) hw)⟩

private theorem table :
    ∀ n : Fin 32, 15 ≤ n.val → (∃ i : Fin 9, (n.val+i.val^2)%9 = 0) →
    ∀ p : Fin 12, 2 ≤ p.val → ∀ q : Fin 12, 2 ≤ q.val → p.val.Coprime q.val →
    p.val*q.val ∣ n.val-8 → small p.val ∧ small q.val ∧
      (Obstruction 7 n.val p.val q.val ∨ Obstruction 19 n.val p.val q.val) := by decide +kernel

private theorem residue_nine {a x y n : ℕ}
    (eq : 9*((a+2)*x+y)+2*x*y = n+x^2+y^2+9*a*y) (xy : x ≤ y) :
    ∃ i : Fin 9, (n+i.val^2)%9 = 0 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le xy
  rw [ht] at eq
  have dv : 9 ∣ n+t^2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right 9 a) (x+t))).mpr
    rw [show n+t^2+9*a*(x+t) = 9*((a+2)*x+(x+t)) by nlinarith only [eq]]
    exact dvd_mul_right _ _
  refine ⟨⟨t%9,Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hh : t%9 ≡ t [MOD 9] := Nat.mod_mod _ _
  exact ((hh.pow 2).add_left n).trans (Nat.modEq_zero_iff_dvd.mpr dv)

/-- Both columns lose prime powers. The cubic remainder is at least 32. -/
theorem thirty_two {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    ∃ n : ℕ, 32 ≤ n ∧ n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b := by
  obtain ⟨n,hn,h⟩ := fifteen ha lt left right miss miss' cap cap'
  refine ⟨n, ?_, h⟩
  by_contra! low
  obtain ⟨x,hx⟩ := cap
  obtain ⟨y,hy⟩ := cap'
  have px := dropPart_two ha left miss
  have py := dropPart_two (Nat.succ_pos a) right miss'
  let p := meet a b x
  let q := meet (a+1) (b+1) y
  have hp : 2 ≤ p := px.trans (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)) (drop_dvd ha hx))
  have hq : 2 ≤ q := py.trans (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos a)))
    (drop_dvd (Nat.succ_pos a) hy))
  have p1 : p ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have q1 : q ∣ b+1 := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have cop : p.Coprime q := Nat.Coprime.of_dvd p1 q1 (by simp)
  have e := linear (ha.trans lt) hx hy h
  have dv : p*q ∣ n-8 := (Nat.modEq_iff_dvd' (by omega : 8 ≤ n)).mp (residues hx hy e)
  have top := Nat.le_of_dvd (by omega : 0 < n-8) dv
  have pm := (Nat.mul_le_mul_left p hq).trans top
  have qm := (Nat.mul_le_mul_right q hp).trans top
  have xy : x ≤ y := by
    have bl := Nat.mul_le_mul_left (a^2) lt.le
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (ha.trans lt) (Nat.succ_pos b))
    nlinarith only [congrArg (· * (b+1)) hx,congrArg (· * b) hy, bl,
      Nat.zero_le (a*b), Nat.zero_le (a^2*b), Nat.zero_le b]
  obtain ⟨sp,sq,ok⟩ := table ⟨n,low⟩ hn (residue_nine e xy)
    ⟨p,by omega⟩ hp ⟨q,by omega⟩ hq cop dv
  have one := split_cube ha hx px sp
  have two := split_cube (Nat.succ_pos a) hy py sq
  exact ok.elim (fun t => blocked (by decide) t one two h)
    (fun t => blocked (by decide) t one two h)

/-- With matching supports and a lost prime power in each column,
the height bound improves by a factor of twenty on the cube of b. -/
theorem sharp {a b : ℕ} (ha : 1000 ≤ a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    5*b^3 < a^5 := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  obtain ⟨n,hn,eq⟩ := thirty_two pa lt left right miss miss' cap cap'
  by_contra! hi
  have big : 50*a ≤ b := by
    by_contra! h
    have h₁ := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    have h₂ := Nat.mul_le_mul_right (a^3) (Nat.pow_le_pow_left ha 2)
    nlinarith only [hi,h₁,h₂,Nat.pow_pos pa (n:=3)]
  have low : 2*((18*a+9)*b^3 + (12*a+8)*b^2) ≤ b^4 := by
    have h : 12*a+8 ≤ 20*b := by omega
    nlinarith only [Nat.mul_le_mul_right (b^2) h,
      Nat.mul_le_mul_right (b^3) (show 2*(18*a+9+20) ≤ b by omega)]
  have lead : 10*((6*a^5+15*a^4+20*a^3)*b) ≤ 61*a^5*b := by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith only [Nat.mul_le_mul_right (a^4) ha,
      Nat.mul_le_mul_right (a^3) ha, Nat.zero_le (a^3)]
  have lhs : 32*b^4 ≤ n*(b*(b+1))^2 := by
    calc
      _ = 32*(b*b)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
  nlinarith only [eq,lhs,low,lead,Nat.mul_le_mul_right b hi,
    Nat.zero_le (a^2*b^2), Nat.zero_le (a^6), Nat.pow_pos pb (n:=4)]

#print axioms thirty_two
#print axioms sharp
end ErdosWoods.Three.Benelux.CubicCaps
