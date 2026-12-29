import Three.BeneluxOverlapEleven
import Three.BeneluxReducedOne
import Three.BeneluxReducedFresh
import Three.BeneluxShared

/-!
# Unrestricted constraints from overlapping pairs

The product of the six entries cannot be a square. In addition, the
two reduced determinants have a common factor that detects equal
multiplicities among primes already present in the triple.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Shared

/-- A square factor can be extracted from a square product of two
coprime natural numbers. -/
private theorem extract_square {a b : ℕ} (co : a.Coprime b) (h : IsSquare (a*b)) :
    IsSquare a := by
  obtain ⟨s,hs⟩ := h
  have eq : (a.gcd s)^2 = a := by
    rw [←Nat.pow_gcd_pow,pow_two,pow_two,←hs,Nat.gcd_mul_left,co.gcd_eq_one,mul_one]
  exact ⟨a.gcd s,by rw [←pow_two,eq]⟩

/-- Even the product over both entire triples must have a prime
with odd multiplicity. The middle support alone separates its two
factors from the other four. -/
theorem six_nonsquare {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    ¬ IsSquare (x*(x+1)*(x+2)*(y*(y+1)*(y+2))) := by
  have mid := same 1 (by decide)
  have cx : (x*(x+2)).Coprime (x+1) :=
    (show x.Coprime (x+1) by simp).mul_left (show (x+2).Coprime (x+1) by
      rw [Nat.coprime_comm]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have cy : (y*(y+2)).Coprime (y+1) :=
    (show y.Coprime (y+1) by simp).mul_left (show (y+2).Coprime (y+1) by
      rw [Nat.coprime_comm]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have cxy : (x*(x+2)).Coprime (y+1) :=
    (Nat.disjoint_primeFactors (by positivity) (by omega)).mp (mid ▸ cx.disjoint_primeFactors)
  have cyx : (y*(y+2)).Coprime (x+1) :=
    (Nat.disjoint_primeFactors (by have := hx.trans lt; positivity) (by omega)).mp
      (mid.symm ▸ cy.disjoint_primeFactors)
  intro h
  rw [show x*(x+1)*(x+2)*(y*(y+1)*(y+2)) = (x*(x+2)*(y*(y+2)))*((x+1)*(y+1)) by ring] at h
  have q := extract_square ((cx.mul_right cxy).mul_left (cyx.mul_right cy)) h
  apply Overlap.positions hx lt same (i:=0) (j:=2) (by decide) (by decide)
  simpa only [Nat.add_zero, show x*y*((x+2)*(y+2))=x*(x+2)*(y*(y+2)) by ring] using q

#print axioms six_nonsquare

open Reduced

/-- The common factor remaining after removing each pair of column gcds. -/
def commonGap (x y : ℕ) := (gap x y).gcd (gap (x+1) (y+1))

theorem determinant_identity (x y : ℕ) :
    x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) * commonGap x y =
      (x.gcd y).gcd ((x+2).gcd (y+2)) * (y-x) := by
  unfold commonGap
  rw [←Nat.gcd_mul_left,Nat.gcd_comm (x.gcd y) ((x+2).gcd (y+2)),←Nat.gcd_mul_right _ (y-x) _]
  congr 1
  · rw [mul_right_comm _ ((x+2).gcd (y+2)),gap_mul,mul_comm]
  · rw [mul_assoc (x.gcd y),mul_assoc (x.gcd y),gap_mul, Nat.add_sub_add_right]

theorem outside_dvd {x y : ℕ} (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) :
    outside x y ∣ commonGap x y := by
  have d (a b : ℕ) : fresh a b ∣ gap a b := Nat.dvd_div_of_mul_dvd (gap_dvd a b)
  rw [←common lt left right]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (d _ _)) ((Nat.gcd_dvd_right _ _).trans (d _ _))

private theorem same_at {X Y p : ℕ} (hx : 0 < X) (lt : X < Y)
    (pp : p.Prime) (hit : X.gcd Y * p ∣ Y-X) :
    X.factorization p = Y.factorization p := by
  have hy := hx.trans lt
  let m := (X.gcd Y).factorization p
  have step := (Nat.mul_dvd_mul (Nat.ordProj_dvd (X.gcd Y) p) (dvd_refl p)).trans hit
  rw [←pow_succ] at step
  have eq : p^(m+1) ∣ X ↔ p^(m+1) ∣ Y := by
    have h := Nat.dvd_add_iff_right (n:=X) step
    rw [Nat.sub_add_cancel lt.le] at h
    exact h
  rw [pp.pow_dvd_iff_le_factorization hx.ne',pp.pow_dvd_iff_le_factorization hy.ne'] at eq
  have mn : m = min (X.factorization p) (Y.factorization p) := by
    unfold m
    rw [Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply]
  omega

/-- Every prime common to the two determinants has unchanged
multiplicity at each of the three positions, possibly zero. -/
theorem stable {x y p : ℕ} (hx : 0 < x) (lt : x < y)
    (pp : p.Prime) (hit : p ∣ commonGap x y) :
    ∀ i < 3, (x+i).factorization p = (y+i).factorization p := by
  have a := hit.trans (Nat.gcd_dvd_left _ _)
  have b := hit.trans (Nat.gcd_dvd_right _ _)
  intro i hi
  apply same_at (by omega) (by omega) pp
  rw [Nat.add_sub_add_right]
  have f := Nat.mul_dvd_mul_left (x.gcd y * (x+1).gcd (y+1)) a
  have s := Nat.mul_dvd_mul_left ((x+1).gcd (y+1) * (x+2).gcd (y+2)) b
  rw [gap_mul] at f
  rw [gap_mul, Nat.add_sub_add_right] at s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact (Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)).trans f
  · exact (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)).trans f
  · exact (Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)).trans s

#print axioms determinant_identity
#print axioms outside_dvd
#print axioms stable

/-- Least multiplier of a square at a single position. -/
def need (a b : ℕ) := high a b / used a b

private theorem times_used (a b : ℕ) : used a b * need a b = high a b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private theorem need_dvd (a b : ℕ) : need a b ∣ b := by
  calc
    _ ∣ used a b * need a b := dvd_mul_left _ _
    _ = high a b := times_used a b
    _ ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

private theorem pays {a b m : ℕ} (ha : 0 < a) (h : b ∣ m*a^2) : need a b ∣ m := by
  have g := Nat.gcd_pos_of_pos_left b ha
  have u : 0 < used a b := Nat.gcd_pos_of_pos_right _ g
  apply Nat.dvd_of_mul_dvd_mul_left u
  rw [times_used,mul_comm (used a b)]
  exact charge ha h

private theorem exact_charge (a b : ℕ) : b * unused a b = need a b * (a.gcd b)^2 := by
  calc
    _ = a.gcd b * (used a b * need a b) * unused a b := by rw [times_used,high_mul]
    _ = need a b * (a.gcd b * (used a b * unused a b)) := by ac_rfl
    _ = _ := by rw [Reduced.split,pow_two]

private theorem four {a b : ℕ} (hb : 0 < b)
    (s : b.primeFactors ⊆ a.primeFactors) (dv : 2 ∣ need a b) : 4 ∣ b := by
  have db := dv.trans (need_dvd a b)
  have da := Nat.dvd_of_mem_primeFactors
    (s (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,db,hb.ne'⟩))
  have h : 2 ∣ high a b := dv.trans (by rw [←times_used];exact dvd_mul_left _ _)
  have d := Nat.mul_dvd_mul (Nat.dvd_gcd da db) h
  rw [high_mul] at d
  exact d

private theorem pay_all {x y m : ℕ} (hx : 0 < x) (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors)
    (mult : ∀ i < 3, y+i ∣ m*(x+i)^2) :
    need x y * need (x+1) (y+1) * need (x+2) (y+2) ∣ m := by
  have cp : (need x y).Coprime (need (x+2) (y+2)) := by
    apply Nat.coprime_of_dvd
    intro p pr a b
    have d : p ∣ 2 := by
      simpa using Nat.dvd_sub (b.trans (need_dvd _ _)) (a.trans (need_dvd _ _))
    have eq := (Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one
    subst p
    have dv := four (hx.trans lt) (inc 0 (by decide)) a
    have ev := four (a:=x+2) (by omega) (inc 2 (by decide)) b
    omega
  have v := Nat.Coprime.of_dvd (need_dvd x y) (need_dvd (x+1) (y+1))
    (show y.Coprime (y+1) by simp)
  have w := Nat.Coprime.of_dvd (need_dvd (x+1) (y+1)) (need_dvd (x+2) (y+2))
    (show (y+1).Coprime (y+2) from Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  exact (cp.mul_left w).mul_dvd_of_dvd_of_dvd
    (v.mul_dvd_of_dvd_of_dvd (pays hx (mult 0 (by decide))) (pays (by omega) (mult 1 (by decide))))
    (pays (by omega) (mult 2 (by decide)))

/-- The two determinants contribute their common factor squared to
every simultaneous quadratic multiplier. This works with one-sided
prime support inclusions. -/
theorem multiplier {x y m : ℕ} (hx : 0 < x) (lt : x < y) (hm : 0 < m)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors)
    (mult : ∀ i < 3, y+i ∣ m*(x+i)^2) :
    y * commonGap x y ^ 2 * (unused x y * unused (x+1) (y+1) * unused (x+2) (y+2))
      < m * ((x.gcd y).gcd ((x+2).gcd (y+2)))^2 := by
  let G := x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2)
  let H := (x.gcd y).gcd ((x+2).gcd (y+2))
  let C := commonGap x y
  let W := unused x y * unused (x+1) (y+1) * unused (x+2) (y+2)
  let M := need x y * need (x+1) (y+1) * need (x+2) (y+2)
  have pay : M ≤ m := Nat.le_of_dvd hm (pay_all hx lt inc mult)
  have id : y*(y+1)*(y+2)*W = M*G^2 := by
    calc
      _ = y*unused x y * ((y+1)*unused (x+1) (y+1)) * ((y+2)*unused (x+2) (y+2)) := by
        unfold W
        ac_rfl
      _ = _ := by
        rw [exact_charge,exact_charge,exact_charge]
        unfold M G
        ring
  have ph : 0 < H := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hx)
  have eq : G*C = H*(y-x) := determinant_identity x y
  change y*C^2*W < m*H^2
  apply Nat.lt_of_mul_lt_mul_right (a:=y^2)
  calc
    _ = y*y*y*W*C^2 := by ring
    _ ≤ y*(y+1)*(y+2)*W*C^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    _ = M*(G*C)^2 := by rw [id,mul_pow G C,mul_assoc M]
    _ ≤ m*(H*(y-x))^2 := by rw [eq];exact Nat.mul_le_mul_right _ pay
    _ = m*H^2*(y-x)^2 := by rw [mul_pow,mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide))
      (Nat.mul_pos hm (Nat.pow_pos ph))

#print axioms multiplier

/-- A prime with an odd change in valuation divides the gap but
cannot occur in its common reduced part. -/
theorem witness {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ y-x ∧ ¬p ∣ commonGap x y ∧
      (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 := by
  obtain ⟨i,hi,p,pp,big,diff⟩ := Overlap.eleven hx lt same
  have xp : p ∣ x+i := by
    by_contra bad
    have miss : ¬p ∣ y+i := fun dv => bad (Nat.dvd_of_mem_primeFactors
      ((same i hi).symm.subset (Nat.mem_primeFactors.mpr ⟨pp,dv,by omega⟩)))
    exact diff (by rw [Nat.factorization_eq_zero_of_not_dvd bad,
      Nat.factorization_eq_zero_of_not_dvd miss])
  have yp := Nat.dvd_of_mem_primeFactors
    ((same i hi).subset (Nat.mem_primeFactors.mpr ⟨pp,xp,by omega⟩))
  refine ⟨i,hi,p,pp,big,?_,fun d => diff (congrArg (· % 2) (stable hx lt pp d i hi)),diff⟩
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub yp xp

#print axioms witness

end Shared
end ErdosWoods.Three.Benelux
