import Three.BeneluxReduced
import Mathlib.Data.Nat.ModEq

/-!
# Opposite signs at an exterior divisor

Take a column X,Y between the two neighbours. Modulo the common part
of its predecessors the column is +1. Modulo the common part of its
successors the column is -1. The signs persist after reducing an
arbitrary ratio X^m/Y^n to lowest terms, even if neither power divides
the other.
-/
set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def upper (a b : ℕ) := (fresh a b).gcd (b+2)
def lower (a b : ℕ) := (fresh a b).gcd (b-1)

structure Signs (X Y A B : ℕ) : Prop where
  x₁ : X ≡ 1 [MOD A]
  y₁ : Y ≡ 1 [MOD A]
  x₂ : B ∣ X+1
  y₂ : B ∣ Y+1
  cop : A.Coprime B

theorem cop_fresh (a b : ℕ) : (b*(b+1)).Coprime (fresh a b) := by
  apply disjoint_prod
  intro p hp
  obtain ⟨mem,h₀,h₁⟩ := Finset.mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors mem
  exact ((pr.coprime_iff_not_dvd.mpr h₀).mul_right
    (pr.coprime_iff_not_dvd.mpr h₁)).symm

theorem upper_signs {a b : ℕ} (lt : a < b) :
    Signs (a+1) (b+1) (a.gcd b) (upper a b) := by
  have d : upper a b ∣ b-a := ((Nat.gcd_dvd_left _ _).trans
    (dvd_mul_left _ _)).trans (gap_dvd a b)
  have c : upper a b ∣ b+2 := Nat.gcd_dvd_right _ _
  refine ⟨?_,?_,?_,c,Nat.Coprime.of_dvd
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_left _ _) (cop_fresh a b)⟩
  · exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ a+1)).mpr (by
      simpa using Nat.gcd_dvd_left a b)).symm
  · exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b+1)).mpr (by
      simpa using Nat.gcd_dvd_right a b)).symm
  · exact (Nat.dvd_add_iff_left d).mpr (show upper a b ∣ a+1+1+(b-a) by
      rwa [show a+1+1+(b-a) = b+2 by omega])

theorem lower_signs {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    Signs a b (lower a b) ((a+1).gcd (b+1)) := by
  have d : lower a b ∣ b-a := ((Nat.gcd_dvd_left _ _).trans
    (dvd_mul_left _ _)).trans (gap_dvd a b)
  have c : lower a b ∣ b-1 := Nat.gcd_dvd_right _ _
  have h := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).mpr c).symm
  exact ⟨((Nat.modEq_iff_dvd' lt.le).mpr d).trans h,h,Nat.gcd_dvd_left _ _,
    Nat.gcd_dvd_right _ _,(Nat.Coprime.of_dvd
      ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_left _ _) (cop_fresh a b)).symm⟩

namespace Signs
variable {X Y A B : ℕ}

private theorem parity {t : ℕ} (d : B ∣ t+1) (m : ℕ) :
    t^m ≡ t^(m%2) [MOD B] := by
  have s : t^2 ≡ 1 [MOD B] := by
    have h := Nat.modEq_zero_iff_dvd.mpr d
    have h' := (h.mul_left t).trans h.symm
    simp only [mul_add,mul_one] at h'
    rw [sq]
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl t) (by
      rw [add_comm t (t*t)]; exact h')
  calc t^m = t^(m%2+2*(m/2)) := by rw [Nat.mod_add_div]
       _ ≡ t^(m%2) [MOD B] := by
          rw [pow_add,pow_mul]
          simpa using ((s.pow (m/2)).mul_left (t^(m%2)))

private theorem res (h : Signs X Y A B) {m n : ℕ} (same : m%2=n%2) :
    X^m ≡ Y^n [MOD B] := by
  have xy := (Nat.modEq_zero_iff_dvd.mpr h.x₂).trans (Nat.modEq_zero_iff_dvd.mpr h.y₂).symm
  have eq : X ≡ Y [MOD B] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
    (by rw [add_comm 1 X,add_comm 1 Y]; exact xy)
  exact (parity h.x₂ m).trans ((same ▸ eq.pow (m%2) : X^(m%2) ≡ Y^(n%2) [MOD B]).trans
    (parity h.y₂ n).symm)

private theorem cpos (h : Signs X Y A B) : A.Coprime X := by
  have hit : A.gcd X ∣ 1 := Nat.modEq_zero_iff_dvd.mp
    ((h.x₁.of_dvd (Nat.gcd_dvd_left A X)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)))
  exact Nat.dvd_one.mp hit

private theorem cneg (h : Signs X Y A B) : B.Coprime X := by
  exact ((show X.Coprime (X+1) by simp).of_dvd_right h.x₂).symm

theorem positive (h : Signs X Y A B) (m n : ℕ) :
    low (X^m) (Y^n) ≡ high (X^m) (Y^n) [MOD A] := by
  apply Nat.ModEq.cancel_left_of_coprime
    ((h.cpos.pow_right m).of_dvd_right (Nat.gcd_dvd_left (X^m) (Y^n)))
  rw [low_mul,high_mul]
  simpa using (h.x₁.pow m).trans (by simpa using (h.y₁.pow n).symm : 1^m ≡ Y^n [MOD A])

theorem same_sign (h : Signs X Y A B) {m n : ℕ} (same : m%2=n%2) :
    low (X^m) (Y^n) ≡ high (X^m) (Y^n) [MOD B] := by
  apply Nat.ModEq.cancel_left_of_coprime
    ((h.cneg.pow_right m).of_dvd_right (Nat.gcd_dvd_left (X^m) (Y^n)))
  rw [low_mul,high_mul]
  exact h.res same

theorem opposite (h : Signs X Y A B) {m n : ℕ} (diff : m%2≠n%2) :
    B ∣ low (X^m) (Y^n) + high (X^m) (Y^n) := by
  apply ((h.cneg.pow_right m).of_dvd_right (Nat.gcd_dvd_left (X^m) (Y^n))).dvd_of_dvd_mul_left
  rw [mul_add,low_mul,high_mul]
  have e := h.res (show m%2=(n+1)%2 by omega)
  rw [pow_succ] at e
  apply Nat.modEq_zero_iff_dvd.mp
  apply (e.add_right (Y^n)).trans
  simpa [mul_add] using (Nat.modEq_zero_iff_dvd.mpr h.y₂).mul_left (Y^n)

theorem combined (h : Signs X Y A B) {m n : ℕ} (same : m%2=n%2) :
    low (X^m) (Y^n) ≡ high (X^m) (Y^n) [MOD A*B] :=
  (Nat.modEq_and_modEq_iff_modEq_mul h.cop).mp ⟨h.positive m n,h.same_sign same⟩

end Signs
#print axioms Signs.combined
#print axioms Signs.opposite
end ErdosWoods.Three.Benelux.Reduced
