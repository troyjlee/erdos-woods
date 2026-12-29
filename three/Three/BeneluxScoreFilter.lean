import Three.BeneluxScoreGap
import Three.BeneluxScoreTest

/-!
# Necessary conditions for a failure of the score test

The exterior gcd divides the product of the reduced gap and a divisor
of two. For very small gaps this leaves no admissible interior gcd.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

private theorem inside {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors)
    (ind : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → a^m ≠ b^n) :
    a.gcd b = 6 ∨ 10 ≤ a.gcd b := by
  by_contra! ng
  have hit {p : ℕ} (h : p ∈ a.primeFactors) : p ∣ a.gcd b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors (same.subset h))
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd ha.ne'
  have mem := hit (Nat.mem_primeFactors.mpr ⟨hp,dp,by omega⟩)
  have uniq (q : ℕ) (h : q ∈ a.primeFactors) : q = p := by
    have gp := Nat.gcd_pos_of_pos_left b (by omega : 0<a)
    have pp := Nat.le_of_dvd gp mem
    have qq := Nat.le_of_dvd gp (hit h)
    have test : ∀ i j k : Fin 10, i.val ≠ 6 → 0 < i.val →
        j.val.Prime → j.val ∣ i.val → k.val.Prime → k.val ∣ i.val → j.val=k.val := by
      decide
    exact test ⟨_,ng.2⟩ ⟨_,qq.trans_lt ng.2⟩ ⟨_,pp.trans_lt ng.2⟩ ng.1 gp
      (Nat.prime_of_mem_primeFactors h) (hit h) hp mem
  let m := a.primeFactorsList.length
  let n := b.primeFactorsList.length
  have A : a = p^m := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    fun h d => uniq _ (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩)
  have B : b = p^n := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    fun h d => uniq _ (same.symm.subset (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩))
  have nz : m ≠ 0 := by intro h; rw [h,pow_zero] at A; omega
  exact ind n m (.inr nz) ((congrArg (·^n) A).trans
    ((Nat.pow_right_comm _ _ _).trans (congrArg (·^m) B.symm)))

private theorem score_range {g e D C H : ℕ} (cp : 0<C) (hd : H ∣ 2)
    (eq : D*H=e*C) (gg : g=6 ∨ 10 ≤ g) (ne : g ≠ e) (bad : g^4 < 2*e^4) :
    4 ≤ D ∧ g^4 < 32*D^4 := by
  have ext : e ≤ 2*D := by
    calc
      e ≤ e*C := Nat.le_mul_of_pos_right _ cp
      _ = D*H := eq.symm
      _ ≤ D*2 := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) hd)
      _ = 2*D := mul_comm _ _
  constructor
  · by_contra! h
    have l := Nat.pow_le_pow_left (show e ≤ 6 by omega) 4
    have r := Nat.pow_le_pow_left (show 6 ≤ g by omega) 4
    have z : ¬10 ≤ g := by
      intro k
      have := Nat.pow_le_pow_left k 4
      omega
    have n := Nat.pow_le_pow_left (show e ≤ 5 by omega) 4
    omega
  have h := Nat.pow_le_pow_left ext 4
  rw [mul_pow] at h
  omega

private theorem gap_overlap_two (x y : ℕ) : overlap x y ∣ 2 := by
  have h : overlap x y ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have j : overlap x y ∣ y+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  simpa using Nat.dvd_sub j h

private theorem weak {a b c d : ℕ} (h : score a b < score c d) :
    (a.gcd b)^4 < 2*(c.gcd d)^4 := by
  unfold score weight at h
  split_ifs at h <;> omega

theorem score_failure {a b : ℕ} (ha : 1 < a) (lt : a < b) (six : 6 ∣ b-a)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : ¬(score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1))) :
    4 ≤ gap a b ∧ (min (a.gcd b) ((a+1).gcd (b+1)))^4 < 32*gap a b ^4 ∧
    b+1 ≠ (a+1)^2 ∧ ¬(b ∣ a^3 ∧ b+1 ∣ (a+1)^3) ∧
    (a ∣ b → ¬ b+1 ∣ (a+1)^4) ∧ (a+1 ∣ b+1 → ¬ b ∣ a^4) := by
  have old : min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
      (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b) < 17 * gap a b ^ 2 :=
    lt_of_not_ge fun h => bad (score_of_refined ha lt left right (refine_test h))
  obtain ⟨_,ind,cubes,_⟩ := allowance_failure ha lt six left right old
  have ne : b+1 ≠ (a+1)^2 := fun h => ind 1 (by decide) 2 1 (by decide) (by rw [pow_one,h])
  have cut : 4 ≤ gap a b ∧ (min (a.gcd b) ((a+1).gcd (b+1)))^4 < 32*gap a b ^4 := by
    by_cases up : score a b < score (a+2) (b+2)
    · have g := inside ha lt left (ind 0 (by decide))
      have dif : a.gcd b ≠ (a+2).gcd (b+2) := by
        intro he
        have d := gap_overlap_two a b
        unfold overlap at d
        rw [←he,Nat.gcd_self] at d
        have := Nat.le_of_dvd (by decide : 0 < 2) d
        omega
      have cp : 0 < commonGap a b := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
      have h := score_range cp (gap_overlap_two a b) (overlaps (by omega)).1 g dif (weak up)
      exact ⟨h.1,lt_of_le_of_lt (Nat.pow_le_pow_left (min_le_left _ _) _) h.2⟩
    have down : score (a+1) (b+1) < score (a-1) (b-1) :=
      lt_of_not_ge (fun h => bad ⟨le_of_not_gt up,h⟩)
    have g := inside (by omega : 1 < a+1) (Nat.succ_lt_succ lt) right (ind 1 (by decide))
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    have dif : (x+2).gcd (y+2) ≠ x.gcd y := by
      intro he
      have d := gap_overlap_two x y
      unfold overlap at d
      rw [he,Nat.gcd_self] at d
      change (x+2).gcd (y+2) = 6 ∨ 10 ≤ (x+2).gcd (y+2) at g
      rw [he] at g
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos (by omega))
    have h := score_range cp (gap_overlap_two x y) (overlaps (by omega)).2 g dif (weak down)
    exact ⟨h.1,lt_of_le_of_lt (Nat.pow_le_pow_left (min_le_right _ _) _) h.2⟩
  exact ⟨cut.1,cut.2,ne,cubes,
    fun l h => ne (Mixed.fourth (by omega) lt left right (.inl ⟨l,h⟩)).1,
    fun r h => ne (Mixed.fourth (by omega) lt left right (.inr ⟨r,h⟩)).1⟩

#print axioms score_failure
end ErdosWoods.Three.Benelux.Shared
