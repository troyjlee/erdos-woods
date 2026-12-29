import Three.Benelux
import Mathlib.Tactic.Ring

/-!
# The case of two divisible positions

Write the larger numbers as `a*U` and `(a+1)*V`. The quotients differ
by `D = (b-a)/(a*(a+1))`, and each is 1 modulo D. The support equations
become two explicit conditions on the neighbours of D.

For D > 1 there are two primitive triples. At least one has abc quality
strictly greater than 265/222. This statement is elementary and uses no
radical estimate as a hypothesis.
-/

set_option autoImplicit false
set_option exponentiation.threshold 69000
namespace ErdosWoods.Three.Benelux.Divisible

def U (a D : ℕ) := 1 + (a+1)*D
def V (a D : ℕ) := 1 + a*D
def index (a b : ℕ) := (b-a)/(a*(a+1))

theorem consecutive (a D : ℕ) : a * U a D + 1 = (a+1) * V a D := by
  unfold U V
  ring

theorem primitive (a D : ℕ) : V a D + D = U a D ∧ (V a D).Coprime D := by
  constructor
  · unfold U V; ring
  · exact (Nat.coprime_add_mul_right_left 1 D a).2 (Nat.coprime_one_left _)

theorem coordinates {a b : ℕ} (lt : a < b) (left : a ∣ b)
    (right : a+1 ∣ b+1) :
    0 < index a b ∧ b = a * U a (index a b) ∧
      b+1 = (a+1) * V a (index a b) ∧ fresh a b ∣ index a b := by
  have dv := gap_dvd a b
  rw [Nat.gcd_eq_left left, Nat.gcd_eq_left right] at dv
  have hd := Nat.mul_div_cancel' (dvd_trans (dvd_mul_right _ _) dv)
  change a * (a+1) * index a b = b-a at hd
  have hb : b = a * U a (index a b) := by
    unfold U
    rw [mul_add,mul_one,← mul_assoc,hd,Nat.add_sub_of_le lt.le]
  refine ⟨?_,hb,by rw [← consecutive,← hb],?_⟩
  · exact Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left _ _) hd.dvd) (Nat.sub_pos_of_lt lt)
  · have hp : 0 < a * (a+1) := Nat.pos_of_dvd_of_pos
      (dvd_trans (dvd_mul_right _ _) dv) (Nat.sub_pos_of_lt lt)
    rw [← hd] at dv
    exact Nat.dvd_of_mul_dvd_mul_left hp dv

private theorem supported_iff {a u : ℕ} (ha : 0 < a) (hu : 0 < u) :
    a.primeFactors = (a*u).primeFactors ↔
      ∀ p, p.Prime → p ∣ u → p ∣ a := by
  rw [Nat.primeFactors_mul ha.ne' hu.ne']
  constructor
  · intro h p hp hpu
    have hmem : p ∈ a.primeFactors := h.symm ▸
      (show p ∈ a.primeFactors ∪ u.primeFactors from Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu.ne'⟩))
    exact Nat.dvd_of_mem_primeFactors hmem
  · intro h
    apply Finset.Subset.antisymm (Finset.subset_union_left)
    exact Finset.union_subset (Finset.Subset.refl _) fun p hp => by
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr,h p pr dv,ha.ne'⟩

private theorem radical_dvd_iff {u n : ℕ} (hu : 0 < u) :
    u.primeFactors.prod id ∣ n ↔ ∀ p, p.Prime → p ∣ u → p ∣ n := by
  constructor
  · intro h p hp hpu
    exact (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu.ne'⟩)).trans h
  · intro h
    by_cases hn : n = 0
    · exact hn ▸ dvd_zero _
    refine (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans (Nat.prod_primeFactors_dvd n)
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,h p pr dv,hn⟩

/-- Complete characterization in terms of the two smaller radicals. -/
theorem support_iff {a D : ℕ} (ha : 0 < a) (hD : 0 < D) :
    (a.primeFactors = (a*U a D).primeFactors ∧
     (a+1).primeFactors = (a*U a D+1).primeFactors) ↔
    ((U a D).primeFactors.prod id ∣ D+1 ∧
     (V a D).primeFactors.prod id ∣ D-1) := by
  have up : 0 < U a D := Nat.add_pos_left Nat.one_pos _
  have vp : 0 < V a D := Nat.add_pos_left Nat.one_pos _
  rw [consecutive,supported_iff ha up,supported_iff (Nat.succ_pos a) vp,
    radical_dvd_iff up,radical_dvd_iff vp]
  have plus : D+1 + a*D = U a D := by unfold U; ring
  have minus : V a D + (D-1) = (a+1)*D := by
    unfold V
    rw [Nat.add_mul, Nat.one_mul]
    omega
  apply and_congr
  · constructor
    · intro h p hp hpu
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (h p hp hpu) D)).mpr (plus.symm ▸ hpu)
    · intro h p hp hpu
      have hit := (Nat.dvd_add_iff_right (h p hp hpu)).mpr (show p ∣ D+1+a*D by rwa [plus])
      refine (hp.dvd_mul.mp hit).resolve_right fun hd => ?_
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (h p hp hpu))
  · constructor
    · intro h p hp hpv
      exact (Nat.dvd_add_iff_right hpv).mpr (by rw [minus]; exact dvd_mul_of_dvd_left (h p hp hpv) D)
    · intro h p hp hpv
      have hit : p ∣ (a+1)*D := by rw [←minus]; exact dvd_add hpv (h p hp hpv)
      refine (hp.dvd_mul.mp hit).resolve_right fun hd => ?_
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd a)).mpr hpv)

/-- The ordinary radical at the large position divides the unscaled product. -/
theorem radical_dvd {a b : ℕ} (ha : 0 < a) (hb : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    (b*1*(b+1)).primeFactors.prod id ∣ a*(a+1) := by
  rw [mul_one,Nat.primeFactors_mul (by omega) (by omega),← left,← right,
    ← Nat.primeFactors_mul (by omega) (by omega)]
  exact Nat.prod_primeFactors_dvd _

/-- The radical of the second triple is supported on D−1, D, D+1. -/
theorem quotient_radical {a D : ℕ} (ha : 0 < a) (hd : 1 < D)
    (left : a.primeFactors = (a*U a D).primeFactors)
    (right : (a+1).primeFactors = (a*U a D+1).primeFactors) :
    (V a D * D * U a D).primeFactors.prod id ∣ (D-1)*D*(D+1) := by
  obtain ⟨hl,hr⟩ := (support_iff ha (by omega : 0 < D)).mp ⟨left,right⟩
  have up : 0 < U a D := Nat.add_pos_left Nat.one_pos _
  have vp : 0 < V a D := Nat.add_pos_left Nat.one_pos _
  have dp : 0 < D := by omega
  have dm : 0 < D - 1 := by omega
  have h₁ : (V a D).primeFactors ⊆ (D-1).primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(radical_dvd_iff vp).mp hr p pr dv,dm.ne'⟩
  have h₂ : (U a D).primeFactors ⊆ (D+1).primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(radical_dvd_iff up).mp hl p pr dv,Nat.succ_ne_zero _⟩
  refine (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans
    (Nat.prod_primeFactors_dvd ((D-1)*D*(D+1)))
  rw [Nat.primeFactors_mul (Nat.mul_pos vp dp).ne' up.ne',Nat.primeFactors_mul vp.ne' dp.ne',
    Nat.primeFactors_mul (Nat.mul_pos dm dp).ne' (Nat.succ_ne_zero D),
    Nat.primeFactors_mul dm.ne' dp.ne']
  exact Finset.union_subset_union (Finset.union_subset_union h₁ (Finset.Subset.refl _)) h₂

/-- These two powers almost balance. The remaining strict inequality
uses 308·222 = 68376 > 68370 = 795·86. -/
private theorem tradeoff {A B c d u : ℕ} (ha : 0 < A) (hd : 1 < d)
    (hA : A ≤ B^2) (hc : A*d ≤ c) (hu : B*d < u)
    (h : c^222 ≤ A^265) : (d^3)^265 < u^222 := by
  have d222 : d^222 ≤ A^43 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos ha (n:=222))
    rw [←mul_pow, ←pow_add]
    exact (Nat.pow_le_pow_left hc _).trans h
  have big : d^308 < u^86 := by
    calc
      d^308 = d^222 * d^86 := pow_add _ 222 86
      _ ≤ (B^2)^43 * d^86 := Nat.mul_le_mul_right _ (d222.trans (Nat.pow_le_pow_left hA _))
      _ = (B*d)^86 := by rw [←pow_mul, mul_pow]
      _ < u^86 := Nat.pow_lt_pow_left hu (by decide)
  by_contra! bad
  have upper := Nat.pow_le_pow_left bad 86
  have lower := Nat.pow_lt_pow_left big (by decide : (222:ℕ) ≠ 0)
  rw [←pow_mul, ←pow_mul, ←pow_mul] at upper
  rw [←pow_mul, ←pow_mul, Nat.mul_comm 86 222] at lower
  exact (lower.trans_le upper).not_ge (Nat.pow_le_pow_right (by omega) (by decide))

/-- For a nonunit index, one of the two primitive triples has
quality strictly larger than 265/222. -/
theorem quality {a D : ℕ} (ha : 0 < a) (hd : 1 < D)
    (left : a.primeFactors = (a*U a D).primeFactors)
    (right : (a+1).primeFactors = (a*U a D+1).primeFactors) :
    let b := a * U a D
    ((b * 1 * (b+1)).primeFactors.prod id)^265 < (b+1)^222 ∨
      ((V a D * D * U a D).primeFactors.prod id)^265 < (U a D)^222 := by
  intro b
  have hA : 0 < a * (a+1) := Nat.mul_pos ha (Nat.succ_pos a)
  have dp : 0 < D := by omega
  have lt : a < b := by
    unfold b U
    rw [mul_add, mul_one]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos ha (Nat.mul_pos (Nat.succ_pos a) dp))
  have h₁ := Nat.le_of_dvd hA (radical_dvd ha lt left right)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hd) dp)
    (Nat.succ_pos D)) (quotient_radical ha hd left right)
  have h₃ : (D-1)*D*(D+1) ≤ D^3 := by
    rw [mul_right_comm, pow_succ D 2]
    have : (D-1)*(D+1) ≤ D^2 := by
      rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, sq]
      omega
    exact Nat.mul_le_mul_right _ this
  have h₄ : a * (a+1) * D ≤ b + 1 := by
    unfold b U
    rw [mul_add a 1, mul_one,←mul_assoc]
    omega
  have h₅ : (a+1)*D < U a D := by unfold U; omega
  apply or_iff_not_imp_left.mpr
  intro low
  have h := (le_of_not_gt low).trans (Nat.pow_le_pow_left h₁ _)
  exact (Nat.pow_le_pow_left (h₂.trans h₃) _).trans_lt
    (tradeoff hA hd (by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.le_succ a)) h₄ h₅ h)

#print axioms coordinates
#print axioms support_iff
#print axioms quality

end ErdosWoods.Three.Benelux.Divisible
