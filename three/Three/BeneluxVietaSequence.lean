import Three.BeneluxVieta

/-!
# The factors of the Vieta orbit

U is the second-order sequence with parameter z+2 and initial values
0 and 1. Consecutive values satisfy a Pell relation. The differences
of consecutive values are all 1 modulo z.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

def U (z : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => (z+2)*U z (n+1)-U z n

namespace U

theorem pell (z : ℤ) (n : ℕ) :
    U z n ^ 2 + U z (n+1) ^ 2 - (z+2)*U z n*U z (n+1) = 1 := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U.eq_3]
    linear_combination ih

theorem residue (z : ℤ) (n : ℕ) : z ∣ U z (n+1) - U z n - 1 := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [U.eq_3]
    convert dvd_add (dvd_mul_right z (U z (n+1))) ih using 1
    ring

theorem doubling (z : ℤ) (n : ℕ) :
    U z (2*n) = U z n * (2*U z (n+1) - (z+2)*U z n) ∧
    U z (2*n+1) = U z (n+1)^2 - U z n^2 := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [Nat.mul_succ, U.eq_3 z (2*n+1), U.eq_3 z (2*n), ih.1, ih.2, U.eq_3 z n]
    constructor <;> ring

/-- When |z+2|≥3, the absolute values more than double at each step. -/
theorem growth {z : ℤ} (hz : 3 ≤ (z+2).natAbs) (n : ℕ) :
    2*(U z n).natAbs < (U z (n+1)).natAbs := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have h : 3*(U z (n+1)).natAbs ≤ ((z+2)*U z (n+1)).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ hz
    rw [U.eq_3]
    omega

theorem gap {z : ℤ} (hz : 3 ≤ (z+2).natAbs) {n : ℕ} (hn : 0 < n) :
    1 < (U z (n+1)-U z n).natAbs := by
  have h := growth hz n
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h' := growth hz n
  change 2*(U z n).natAbs < (U z n.succ).natAbs at h'
  omega

theorem difference {z : ℤ} {n : ℕ} (h : Covers (U z (n+1) - U z n) z) :
    U z (n+1)-U z n = 1 ∨ U z (n+1)-U z n = -1 := by
  apply h.unit
  intro p hp d e
  have hit := dvd_sub d (e.trans (residue z n))
  exact apart_one _ p hp d (by simpa using hit)

/-- An index divisible by four is impossible already at index four. -/
private theorem no_four {z : ℤ} (hz : 3 ≤ (z+2).natAbs) (h : Covers (U z 4) z) : False := by
  have e : U z 4 = (z+2)*((z+2)^2-2) := by simp [U]; ring
  have only (p : ℕ) (hp : p.Prime) (d : (p:ℤ) ∣ (z+2)^2-2) : p = 2 := by
    have dp := h p hp (by rw [e]; exact dvd_mul_of_dvd_right d _)
    have d2 := dvd_sub d (dvd_mul_of_dvd_left dp (z+4))
    rw [show (z+2)^2-2-z*(z+4) = 2 by ring] at d2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast d2)
  have hi : 2 < (z+2)^2 - 2 := by
    rcases (show z+2 ≤ -3 ∨ 3 ≤ z+2 by omega) with h|h <;> nlinarith
  have h4 : ¬(4:ℤ) ∣ (z+2)^2-2 := by
    have h := Int.sq_emod_four (z+2)
    omega
  generalize (z+2)^2-2 = m at only hi h4
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show m.natAbs ≠ 1 by omega)
  have h2 := Int.natCast_dvd.mpr dp
  rw [only p hp h2] at h2
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show m.natAbs / 2 ≠ 1 by omega)
  rw [only q hq (Int.natCast_dvd.mpr (dq.trans (Nat.div_dvd_of_dvd (by omega))))] at dq
  omega

/-- A term with every prime dividing z has index at most two. -/
theorem short {z : ℤ} (hz : 3 ≤ (z+2).natAbs) {n : ℕ} (h : Covers (U z n) z) :
    n ≤ 2 := by
  by_cases small : n ≤ 2
  · exact small
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · rw [← two_mul] at hm
    have e : U z m ∣ U z n := by rw [hm, (doubling z m).1]; exact dvd_mul_right _ _
    have step : m ≤ 2 := short hz (n:=m) (fun p hp d => h p hp (d.trans e))
    have eq : n = 4 := by omega
    rw [eq] at h
    exact False.elim (no_four hz h)
  · have e : U z (m+1)-U z m ∣ U z n := by
      rw [hm,(doubling z m).2,sq_sub_sq]
      exact dvd_mul_left _ _
    have d := difference (n:=m) (z:=z) (fun p hp a => h p hp (a.trans e))
    have g := gap hz (show 0 < m by omega)
    omega
termination_by n
decreasing_by omega

end U
#print axioms U.short
end ErdosWoods.Three.Benelux.Vieta
