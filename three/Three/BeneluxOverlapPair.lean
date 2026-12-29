import Three.BeneluxOverlapPell
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The square classes of products at two matching positions differ

For distance one or two, the product of the entries at the first
start and its counterpart at the second start cannot have the same
prime support and the same multiplicity parities. Taking the gcd
as common coefficient keeps primes with even multiplicities.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Overlap
open Pell

private theorem quotient_square {X Y : ℕ} (hx : 0 < X) (h : IsSquare (X*Y)) :
    ∃ u : ℕ, X = X.gcd Y * u^2 := by
  obtain ⟨s,hs⟩ := h
  have g : X.gcd Y ∣ s := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [pow_two, pow_two, ←hs]
    exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have eq : (X.gcd s)^2 = X * X.gcd Y := by
    rw [←Nat.pow_gcd_pow,pow_two,pow_two,←hs,Nat.gcd_mul_left]
  have gp := Nat.gcd_pos_of_pos_left Y hx
  obtain ⟨u,du⟩ := Nat.dvd_gcd (Nat.gcd_dvd_left X Y) g
  rw [du, mul_pow, pow_two (X.gcd Y)] at eq
  exact ⟨u,Nat.eq_of_mul_eq_mul_left gp (by rw [←mul_assoc,eq,mul_comm])⟩

private theorem solution {D X n u : ℕ} (hn : 1 < n)
    (hu : X = D*u^2) (hx : 0 < X) (eq : n^2 = 1 + X)
    (sub : X.primeFactors ⊆ D.primeFactors) :
    ∃ a : Solution₁ (D:ℤ), a.x = (n:ℤ) ∧ IsFundamental a := by
  have pos : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have pell : (n:ℤ)^2 - (D:ℤ)*(u:ℤ)^2 = 1 :=
    sub_eq_iff_eq_add.mpr (by exact_mod_cast eq.trans (by rw [hu]))
  let a := Solution₁.mk n u pell
  refine ⟨a,rfl,fundamental (by change 1 < (n:ℤ); omega) (by change 0 < (u:ℤ); omega) ?_⟩
  intro p hp py
  have pu : p ∣ u := Int.natCast_dvd_natCast.mp py
  have px : p ∣ X := by
    rw [hu]
    exact dvd_mul_of_dvd_right (dvd_pow pu (by decide : 2 ≠ 0)) _
  exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors (sub
    (Nat.mem_primeFactors.mpr ⟨hp,px,hx.ne'⟩)))

/-- Injectivity of the pair of invariants (prime support, square class)
on positive integers one below a square. -/
theorem pred_square {X Y m n : ℕ} (hm : 1 < m) (lt : m < n)
    (hX : m^2 = 1+X) (hY : n^2 = 1+Y) (same : X.primeFactors = Y.primeFactors) :
    ¬ IsSquare (X*Y) := by
  have hx : 0 < X := by nlinarith
  have hy : 0 < Y := by nlinarith
  intro square
  have sub : X.primeFactors ⊆ (X.gcd Y).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors (same.subset hp)), (Nat.gcd_pos_of_pos_left _ hx).ne'⟩
  obtain ⟨u,hu⟩ := quotient_square hx square
  obtain ⟨v,hv⟩ := quotient_square hy (show IsSquare (Y*X) by rwa [mul_comm])
  rw [Nat.gcd_comm] at hv
  obtain ⟨a,ax,af⟩ := solution hm hu hx hX sub
  obtain ⟨b,bx,bf⟩ := solution (hm.trans lt) hv hy hY (same.symm.subset.trans sub)
  rw [af.subsingleton bf, bx] at ax
  omega

/-- The total products need only have equal support, without matching
the two positions separately. -/
theorem pair {x y k : ℕ} (hx : 0 < x) (lt : x < y) (hk : k = 1 ∨ k = 2)
    (same : (x*(x+k)).primeFactors = (y*(y+k)).primeFactors) :
    ¬ IsSquare ((x*(x+k))*(y*(y+k))) := by
  have hy := hx.trans lt
  rcases hk with rfl | rfl
  · have h := pred_square (m:=2*x+1) (n:=2*y+1) (X:=4*(x*(x+1))) (Y:=4*(y*(y+1)))
      (by omega) (by omega) (by ring) (by ring) (by
        rw [Nat.primeFactors_mul (show 4 ≠ (0:ℕ) by decide) (by positivity),
          Nat.primeFactors_mul (show 4 ≠ (0:ℕ) by decide) (by positivity), same])
    rintro ⟨s,eq⟩
    exact h ⟨4*s,by rw [show 4*(x*(x+1))*(4*(y*(y+1))) =
      4*4*(x*(x+1)*(y*(y+1))) by ring, eq]; ring⟩
  · exact pred_square (m:=x+1) (n:=y+1) (by omega) (by omega) (by ring) (by ring) same

theorem positions {x y i j : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (ij : i < j) (hj : j < 3) :
    ¬ IsSquare ((x+i)*(y+i)*((x+j)*(y+j))) := by
  have he : ((x+i)*(x+j)).primeFactors = ((y+i)*(y+j)).primeFactors := by
    rw [Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega),
      same i (by omega),same j hj]
  have h := pair (x:=x+i) (y:=y+i) (k:=j-i) (by omega) (by omega) (by omega)
    (by simpa only [Nat.add_assoc,Nat.add_sub_of_le ij.le] using he)
  rw [Nat.add_assoc x, Nat.add_sub_of_le ij.le,Nat.add_assoc y, Nat.add_sub_of_le ij.le] at h
  rwa [show (x+i)*(y+i)*((x+j)*(y+j)) = (x+i)*(x+j)*((y+i)*(y+j)) by ring]

#print axioms positions
end ErdosWoods.Three.Benelux.Overlap
