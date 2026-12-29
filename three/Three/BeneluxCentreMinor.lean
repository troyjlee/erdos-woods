import Three.BeneluxPairs
import Three.BeneluxReducedMinors

/-!
# The two endpoint gcds constrain the valuation minors of the centre

At a centre supported on p and q, cancelling p in the ratio of two
powers leaves a pure power of q on just one side. Its exponent is
the normalized absolute determinant of the two valuation vectors.
Both endpoint gcds test this power, with a sign fixed by the parity
of the primitive cancelling exponents.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

theorem centre_ne {x y m n : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) (nz : m ≠ 0 ∨ n ≠ 0) :
    (x+1)^m ≠ (y+1)^n := by
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have six := gap_six hx same
  rcases obstruction lt a.symm.subset c.symm.subset (by omega) with h|h
  · exact (upper_exception hx lt a b h nz).1
  exact (lower_exception (a:=x+1) (b:=y+1) (by omega) (by omega) b c
    (by simpa [lower] using h) nz).1

private theorem single {A B q e : ℕ} (hq : q.Prime) (co : A.Coprime B)
    (eq : q^e = A*B) : A = 1 ∨ B = 1 := by
  by_cases h : q ∣ A
  · have c := (co.of_dvd_left h).symm
    exact .inr ((c.pow_right e).eq_one_of_dvd (by rw [eq]; exact dvd_mul_left _ _))
  have c := (hq.coprime_iff_not_dvd.mpr h).symm
  exact .inl ((c.pow_right e).eq_one_of_dvd (by rw [eq]; exact dvd_mul_right _ _))

theorem centre_minor {x y p q : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (pq : p ≠ q) (supp : (x+1).primeFactors = {p,q}) :
    let X := x+1
    let Y := y+1
    let d := minor X Y p q
    let m := slope Y X p
    let n := slope X Y p
    0 < d ∧ x.gcd y ∣ q^d-1 ∧
      (x+2).gcd (y+2) ∣ (if m%2=n%2 then q^d-1 else q^d+1) := by
  intro X Y d m n
  have hp : p ∈ X.primeFactors := by unfold X;rw [supp];simp
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (n:=X) (by unfold X;rw [supp];simp)
  let U := low (X^m) (Y^n)
  let V := high (X^m) (Y^n)
  have eq : q^d = U*V := by
    have h := volume_eq (X:=X) (Y:=Y) (by omega) (by omega) (same 1 (by decide)) hp
    unfold volume at h
    rw [show X.primeFactors = {p,q} from supp, Finset.erase_insert (by simp [pq]),
      Finset.prod_singleton] at h
    exact h
  have co : U.Coprime V := Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left _ (pow_pos (by omega : 0 < X) m))
  have one := single hq co eq
  have pos : 0 < spread U V :=
    width_pos (centre_ne (m:=m) (n:=n) hx lt same (.inr (slope_pos hp).ne'))
  have diff : spread U V = q^d - 1 := by
    unfold spread
    rw [eq]
    rcases one with h|h
    · rw [h,one_mul]
      have : 0 < V := Nat.pos_of_mul_pos_left (eq ▸ pow_pos hq.pos d : 0 < U*V)
      omega
    rw [h,mul_one]
    have : 0 < U := low_pos (pow_pos (by omega : 0 < X) m)
    omega

  refine ⟨?_,?_,?_⟩
  · rw [diff] at pos
    by_contra! h
    rw [show d=0 by omega,pow_zero] at pos
    omega
  · rw [←diff]
    exact spread_dvd ((upper_signs lt).positive m n)
  have s := lower_signs (a:=x+1) (b:=y+1) (by omega) (by omega)
  split
  · rename_i par
    rw [←diff]
    exact spread_dvd (s.same_sign par)
  rename_i par
  have sum : q^d+1 = U+V := by
    rw [eq]
    rcases one with h|h <;> rw [h] <;> simp [add_comm]
  rw [sum]
  exact s.opposite par

#print axioms centre_ne
#print axioms centre_minor
end ErdosWoods.Three.Benelux.Shared
