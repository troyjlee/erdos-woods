import Three.BeneluxDescent
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Excluding the two closest cubic remainders

When the remainder is 2 or 14, its difference from 8 forces both bigger
entries to be a prime times a cube, with the two primes being 2 and 3.
Reducing the identity again modulo 13 or 7 eliminates those cases.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.Benelux.CubicCaps

def meet (a b x : ℕ) := Nat.gcd (a.gcd b) x

theorem linear {a b x y n : ℕ} (hb : 0 < b)
    (hx : a^3 = b*x) (hy : (a+1)^3 = (b+1)*y)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    9*((a+2)*x+y)+2*x*y = n+x^2+y^2+9*a*y := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.mul_pos hb (show 0 < b+1 by omega)) (n:=2))
  calc
    _ = 9*((a+2)*(b*x)*b*(b+1)^2+((b+1)*y)*b^2*(b+1)) +
        2*(b*x)*((b+1)*y)*b*(b+1) := by ring
    _ = n*(b*(b+1))^2+(b*x)^2*(b+1)^2+((b+1)*y)^2*b^2+9*a*((b+1)*y)*b^2*(b+1) := by
      rw [← hx, ← hy]
      nlinarith only [h]
    _ = _ := by ring

theorem residues {a b x y n : ℕ}
    (hx : a^3 = b*x) (hy : (a+1)^3 = (b+1)*y)
    (h : 9*((a+2)*x+y)+2*x*y = n+x^2+y^2+9*a*y) :
    8 ≡ n [MOD meet a b x * meet (a+1) (b+1) y] := by
  have lb : meet a b x ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have rb : meet (a+1) (b+1) y ∣ b+1 :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have cp := Nat.Coprime.of_dvd lb rb
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
  constructor
  · have A : a ≡ 0 [MOD meet a b x] := Nat.modEq_zero_iff_dvd.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have B := Nat.modEq_zero_iff_dvd.mpr lb
    have X : x ≡ 0 [MOD meet a b x] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
    have Y : y ≡ 1 [MOD meet a b x] := by
      have t := (B.add_right 1).mul_right y
      rw [←hy] at t
      simpa using t.symm.trans ((A.add_right 1).pow 3)
    have l := ((((A.add_right 2).mul X).add Y).mul_left 9).add ((X.mul_left 2).mul Y)
    have r := (((X.pow 2).add_left n).add (Y.pow 2)).add ((A.mul_left 9).mul Y)
    rw [h] at l
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by simpa using l.symm.trans r)
  · have A : a+1 ≡ 0 [MOD meet (a+1) (b+1) y] := Nat.modEq_zero_iff_dvd.mpr
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have B := Nat.modEq_zero_iff_dvd.mpr rb
    have Y : y ≡ 0 [MOD meet (a+1) (b+1) y] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
    have X : x ≡ 1 [MOD meet (a+1) (b+1) y] := by
      have e : x+(a+1)^3 = (b+1)*x+3*a*(a+1)+1 := by nlinarith only [hx]
      have t := (A.pow 3).add_left x
      rw [e] at t
      simpa using t.symm.trans (((B.mul_right x).add (A.mul_left (3*a))).add_right 1)
    rw [show a+2 = a+1+1 from rfl] at h
    have l := ((((A.add_right 1).mul X).add Y).mul_left 9).add ((X.mul_left 2).mul Y)
    have r := (((X.pow 2).add_left n).add (Y.pow 2)).add (Y.mul_left (9*a))
    rw [h] at l
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by simpa using l.symm.trans r)

theorem quotient_cube {a b x : ℕ} (ha : 0 < a) (hx : a^3 = b*x) :
    (a/a.gcd b)^3 ∣ x := by
  let u := a.gcd b
  let r := a / u
  let s := b / u
  have pu : 0 < u := Nat.gcd_pos_of_pos_left _ ha
  have ua : u*r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have ub : u*s = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have h : s*x = r^3*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left pu
    rw [←ua, ←ub] at hx
    nlinarith only [hx]
  apply ((Nat.coprime_div_gcd_div_gcd pu).pow_left 3).dvd_of_dvd_mul_left
  exact ⟨u^2,h⟩

theorem drop_dvd {a b x : ℕ} (ha : 0 < a) (hx : a^3 = b*x) :
    dropPart a b ∣ meet a b x := by
  have r : dropPart a b ∣ a / a.gcd b := Nat.gcd_dvd_left _ _
  exact Nat.dvd_gcd (Nat.dvd_gcd (r.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
    (Nat.gcd_dvd_right _ _)) (r.trans
    ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (quotient_cube ha hx)))

theorem decomposition {a b x p : ℕ} (ha : 0 < a) (hx : a^3 = b*x)
    (hd : 2 ≤ dropPart a b) (hp : Nat.Prime p) (eq : meet a b x = p) :
    ∃ c, b = p*c^3 := by
  have e : dropPart a b = p := (hp.eq_one_or_self_of_dvd _
    (by rw [←eq]; exact drop_dvd ha hx)).resolve_left (by omega)
  have pr : p ∣ a / a.gcd b := by rw [←e]; exact Nat.gcd_dvd_left _ _
  have pb : p ∣ b := by rw [←e]; exact Nat.gcd_dvd_right _ _
  have pu : p ∣ a.gcd b := by rw [←eq]; exact Nat.gcd_dvd_left _ _
  have pa : p*p ∣ a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)) ▸ Nat.mul_dvd_mul pu pr
  have px : p*p ∣ x := (show p*p ∣ p^3 by exact ⟨p, by ring⟩).trans
    ((pow_dvd_pow_of_dvd pr 3).trans (quotient_cube ha hx))
  obtain ⟨c,hc⟩ := pb
  have cp : c.Coprime (p*x) := by
    apply Nat.coprime_of_dvd
    intro q hq qc qm
    have qx : q ∣ x := by
      rcases hq.dvd_mul.mp qm with qp | qx
      · exact qp.trans ((dvd_mul_right p p).trans px)
      · exact qx
    have qb : q ∣ b := qc.trans (hc.symm ▸ dvd_mul_left c p)
    have qa : q ∣ a := hq.dvd_of_dvd_pow (hx.symm ▸ dvd_mul_of_dvd_left qb x)
    have qp : q ∣ p := by rw [←eq]; exact Nat.dvd_gcd (Nat.dvd_gcd qa qb) qx
    have pq : p*q ∣ p := by
      have pb' : p*q ∣ b := hc.symm ▸ Nat.mul_dvd_mul_left p qc
      have pq' : p*q ∣ meet a b x := Nat.dvd_gcd
        (Nat.dvd_gcd ((Nat.mul_dvd_mul_left p qp).trans pa) pb')
        ((Nat.mul_dvd_mul_left p qp).trans px)
      rwa [eq] at pq'
    exact hq.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa using pq))
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one)
    (show c*(p*x) = a^3 by rw [hx, hc]; ring)
  exact ⟨d, by rw [hc,hd]⟩

/-- At modulus m, the small certificates below have just two
residual variables. The two cubes are checked separately. -/
def Obstruction (m n p q : ℕ) : Prop :=
  ∀ a b : Fin m, (∃ c : Fin m, b.val = p*c.val^3 % m) →
    (∃ d : Fin m, (b.val+1)%m = q*d.val^3 % m) →
    (n*(b.val*(b.val+1))^2 + 15*a.val^2*b.val^2 + a.val^6) % m ≠
      ((18*a.val+9)*b.val^3 + (12*a.val+8)*b.val^2 +
      (6*a.val^5+15*a.val^4+20*a.val^3)*b.val) % m

instance (m n p q : ℕ) : Decidable (Obstruction m n p q) := by
  unfold Obstruction
  infer_instance

theorem blocked {a b n m p q : ℕ} (hm : 0 < m) (stop : Obstruction m n p q)
    (hp : ∃ c, b = p*c^3) (hq : ∃ d, b+1 = q*d^3)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) : False := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hq
  have A : a%m ≡ a [MOD m] := Nat.mod_mod _ _
  have B : b%m ≡ b [MOD m] := Nat.mod_mod _ _
  apply stop ⟨a%m,Nat.mod_lt _ hm⟩ ⟨b%m,Nat.mod_lt _ hm⟩
  · refine ⟨⟨c%m,Nat.mod_lt _ hm⟩, ?_⟩
    change b%m = p*(c%m)^3 %m
    rw [hc]
    exact (((show c%m ≡ c [MOD m] from Nat.mod_mod _ _).pow 3).mul_left p).symm
  · refine ⟨⟨d%m,Nat.mod_lt _ hm⟩, ?_⟩
    change (b%m+1)%m = q*(d%m)^3 %m
    have t := B.add_right 1
    rw [hd] at t
    exact t.trans (((show d%m ≡ d [MOD m] from Nat.mod_mod _ _).pow 3).mul_left q).symm
  · have L := ((((B.mul (B.add_right 1)).pow 2).mul_left n).add
      (((A.pow 2).mul_left 15).mul (B.pow 2))).add (A.pow 6)
    have R := ((((A.mul_left 18).add_right 9).mul (B.pow 3)).add
      (((A.mul_left 12).add_right 8).mul (B.pow 2))).add
      (((((A.pow 5).mul_left 6).add ((A.pow 4).mul_left 15)).add ((A.pow 3).mul_left 20)).mul B)
    rw [h] at L
    exact L.trans R.symm

theorem modThirteen : Obstruction 13 2 2 3 ∧ Obstruction 13 2 3 2 := by decide +kernel
theorem modSeven : Obstruction 7 14 2 3 ∧ Obstruction 7 14 3 2 := by decide +kernel

theorem meets {a b n : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    ∃ p q : ℕ, 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q ∧ 8 ≡ n [MOD p*q] ∧
      (p.Prime → ∃ c, b = p*c^3) ∧ (q.Prime → ∃ d, b+1 = q*d^3) := by
  obtain ⟨x,hx⟩ := cap
  obtain ⟨y,hy⟩ := cap'
  have l := dropPart_two ha left miss
  have r := dropPart_two (Nat.succ_pos a) right miss'
  have lp : 0 < meet a b x := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have rp : 0 < meet (a+1) (b+1) y :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos a))
  have lb : meet a b x ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have rb : meet (a+1) (b+1) y ∣ b+1 :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  exact ⟨_, _, l.trans (Nat.le_of_dvd lp (drop_dvd ha hx)),
    r.trans (Nat.le_of_dvd rp (drop_dvd (Nat.succ_pos a) hy)),
    Nat.Coprime.of_dvd lb rb (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)),
    residues hx hy (linear (ha.trans lt) hx hy h),
    fun hp => decomposition ha hx l hp rfl,
    fun hq => decomposition (Nat.succ_pos a) hy r hq rfl⟩

theorem fifteen {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    ∃ n : ℕ, 15 ≤ n ∧ n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b := by
  obtain ⟨n,low,h⟩ := alternatives ha lt left right miss miss' cap cap'
  refine ⟨n,?_,h⟩
  by_contra! small
  have near : n = 2 ∨ n = 14 := by omega
  obtain ⟨p,q,hp,hq,_,hm,l,r⟩ := meets ha lt left right miss miss' cap cap' h
  have div : p*q ∣ 6 := by
    rcases near with rfl | rfl
    · exact (Nat.modEq_iff_dvd' (by decide : 2 ≤ 8)).mp hm.symm
    · exact (Nat.modEq_iff_dvd' (by decide : 8 ≤ 14)).mp hm
  have pq := Nat.le_of_dvd (by decide : 0 < 6) div
  have split : p=2 ∧ q=3 ∨ p=3 ∧ q=2 := by
    have four : ¬4 ∣ (6 : ℕ) := by decide
    have pl := Nat.mul_le_mul_left p hq
    have ql := Nat.mul_le_mul_right q hp
    rcases (show p=2 ∨ p=3 by omega) with rfl | rfl <;>
      rcases (show q=2 ∨ q=3 by omega) with rfl | rfl <;> first | exact (four div).elim | omega
  rcases split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases near with rfl | rfl
  · exact blocked (by decide) modThirteen.1 (l (by decide)) (r (by decide)) h
  · exact blocked (by decide) modSeven.1 (l (by decide)) (r (by decide)) h
  · exact blocked (by decide) modThirteen.2 (l (by decide)) (r (by decide)) h
  · exact blocked (by decide) modSeven.2 (l (by decide)) (r (by decide)) h

#print axioms fifteen

end ErdosWoods.Three.Benelux.CubicCaps
