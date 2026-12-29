import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Matching triples modulo eight

At odd starts use quadratic reciprocity across the odd endpoints.
At even starts cross the odd middle term with the odd half of an
endpoint in the opposite triple. Only the residues 0 and 6 can
exchange places. Extra divisibility at the endpoints fixes which
entry is divisible by eight and the exact power in the cube column.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
open scoped NumberTheorySymbols

private theorem jacobi_of_support {u v : ℤ} {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, (p:ℤ) ∣ u-v) : J(u | n) = J(v | n) := by
  have expand (z : ℤ) : J(z | n) = (n.primeFactorsList.map fun p => J(z | p)).prod := by
    have hs := jacobiSym.list_prod_right (a:=z) (l:=n.primeFactorsList)
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
    rwa [Nat.prod_primeFactorsList hn.ne'] at hs
  rw [expand, expand]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr
    (h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))).symm

private theorem crossed {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1)
    (e : a.primeFactors = b.primeFactors)
    (f : (a+2).primeFactors = (b+2).primeFactors) :
    (if a%4 = 3 ∧ (b+2)%4 = 3 then -J(2 | a) else J(2 | a)) = J(-2 | b+2) := by
  have l : J((b+2:ℕ) | a) = J(2 | a) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [e] at hp
    rw [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
    exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
  have r : J(a | b+2) = J(-2 | b+2) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [← f] at hp
    rw [sub_neg_eq_add]
    exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
  have h := jacobiSym.quadratic_reciprocity_if ha (show (b+2)%2 = 1 by omega)
  rwa [l, r] at h

/-- Cross the odd entries in both directions and use the two supplementary laws. -/
theorem odd_pair_mod_eight {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1)
    (e : a.primeFactors = b.primeFactors)
    (f : (a+2).primeFactors = (b+2).primeFactors) : a%8 = b%8 := by
  have h := crossed ha hb e f
  have g := crossed hb ha e.symm f.symm
  have ha' : (a+2)%2 = 1 := by omega
  have hb' : (b+2)%2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr ha), jacobiSym.at_neg_two (Nat.odd_iff.mpr hb'),
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight] at h
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hb), jacobiSym.at_neg_two (Nat.odd_iff.mpr ha'),
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈'_nat_eq_if_mod_eight] at g
  simp only [ha, hb, ha', hb', one_ne_zero, ↓reduceIte] at h g
  omega

namespace EvenCross

variable {a x y : ℕ}

private theorem left (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ha : a%2 = 1) (eq : x = 2*a) (hb : (y+1)%2 = 1) :
    (if a%4 = 3 ∧ (y+1)%4 = 3 then (-1:ℤ) else 1) * J(2 | y+1) =
      J(-1 | y+1) := by
  have l : J((y+1:ℕ) | a) = 1 := by
    rw [← jacobiSym.one_left a]
    apply jacobi_of_support (by omega)
    intro p hp
    rw [Nat.cast_succ,add_sub_cancel_right]
    have d : a ∣ x := eq.symm ▸ dvd_mul_left _ _
    have u := Nat.primeFactors_mono d hx.ne' hp
    rw [show x.primeFactors = y.primeFactors from same 0 (by decide)] at u
    exact_mod_cast Nat.dvd_of_mem_primeFactors u
  have r : J(x | y+1) = J(-1 | y+1) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [← same 1 (by decide)] at hp
    rw [sub_neg_eq_add]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have e := jacobiSym.quadratic_reciprocity_if ha hb
  rw [l] at e
  rw [eq,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,← e,mul_comm] at r
  exact r

private theorem right (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ha : a%2 = 1) (eq : x+2 = 2*a) (hb : (y+1)%2 = 1) :
    (if a%4 = 3 ∧ (y+1)%4 = 3 then -J(-1 | a) else J(-1 | a)) * J(2 | y+1) =
      1 := by
  have l : J((y+1:ℕ) | a) = J(-1 | a) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [Nat.cast_succ,sub_neg_eq_add]
    have d : a ∣ x+2 := eq.symm ▸ dvd_mul_left _ _
    have u := Nat.primeFactors_mono d (by omega : x+2 ≠ 0) hp
    rw [same 2 (by decide)] at u
    rw [show (y:ℤ)+1+1 = ↑(y+2:ℕ) by omega]
    exact_mod_cast Nat.dvd_of_mem_primeFactors u
  have r : J((x+2:ℕ) | y+1) = 1 := by
    rw [← jacobiSym.one_left (y+1)]
    apply jacobi_of_support (by omega)
    intro p hp
    rw [← same 1 (by decide)] at hp
    rw [show (↑(x+2:ℕ):ℤ) - 1 = ↑(x+1:ℕ) by omega]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have e := jacobiSym.quadratic_reciprocity_if ha hb
  rw [l] at e
  rw [eq,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,← e,mul_comm] at r
  exact r


private theorem alternatives (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ex : 2 ∣ x) (ey : 2 ∣ y) :
    (x%4 = 2 → y%8 ≠ 4 ∧ (x%8 = 2 → y%8 ≠ 6)) ∧
    (x%4 = 0 → y%8 ≠ 2 ∧ (x%8 = 4 → y%8 ≠ 0)) := by
  have hb : (y+1)%2 = 1 := by omega
  constructor
  · intro h
    have a : (x/2)%2 = 1 := by omega
    have w := left hx hy same a (by omega) hb
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hb),jacobiSym.at_neg_one (Nat.odd_iff.mpr hb),
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at w
    split_ifs at w <;> omega
  intro h
  have a : ((x+2)/2)%2 = 1 := by omega
  have w := right hx hy same a (by omega) hb
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hb),jacobiSym.at_neg_one (Nat.odd_iff.mpr a),
    ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at w
  split_ifs at w <;> omega

theorem even (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ex : 2 ∣ x) (ey : 2 ∣ y) :
    x%8 = y%8 ∨ x%8 = 0 ∧ y%8 = 6 ∨ x%8 = 6 ∧ y%8 = 0 := by
  have a := alternatives hx hy same ex ey
  have b := alternatives hy hx (fun i h => (same i h).symm) ey ex
  omega

end EvenCross

theorem triple_mod_eight {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    x%8 = y%8 ∨ x%8 = 0 ∧ y%8 = 6 ∨ x%8 = 6 ∧ y%8 = 0 := by
  have h : x.primeFactors = y.primeFactors := same 0 (by decide)
  have p : 2 ∣ x ↔ 2 ∣ y := by
    simpa [Nat.mem_primeFactors,Nat.prime_two,hx.ne',hy.ne'] using
      (show 2 ∈ x.primeFactors ↔ 2 ∈ y.primeFactors by rw [h])
  by_cases ex : 2 ∣ x
  · exact EvenCross.even hx hy same ex (p.mp ex)
  exact .inl (odd_pair_mod_eight (by omega) (by omega) h (same 2 (by decide)))


theorem triple_mod_eight_of_support {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h₀ : x.primeFactors = y.primeFactors)
    (h₁ : (x+1).primeFactors = (y+1).primeFactors)
    (h₂ : (x+2).primeFactors = (y+2).primeFactors) :
    x%8 = y%8 ∨ x%8 = 0 ∧ y%8 = 6 ∨ x%8 = 6 ∧ y%8 = 0 := by
  apply triple_mod_eight hx hy
  intro i hi
  interval_cases i
  · exact h₀
  · exact h₁
  · exact h₂


private theorem once_even {n : ℕ} (h : 2 ∣ n) (h' : ¬4 ∣ n) (e : ℕ) :
    ¬2^(e+1) ∣ n^e := by
  obtain ⟨a,rfl⟩ := h
  rw [pow_succ,mul_pow]
  intro d
  have : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow
    (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^e) d)
  omega

/-- With a square cap and a cube cap at the two endpoints, crossing
residues forces the cube endpoint of the larger triple to be 8 modulo 16. -/
theorem crossed_square_cube {x y i j : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (sep : i+2=j ∨ j+2=i)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3)
    (cross : x%8 ≠ y%8) :
    8 ∣ x+i ∧ 2 ∣ y+i ∧ ¬4 ∣ y+i ∧ 2 ∣ x+j ∧ ¬4 ∣ x+j ∧ (y+j)%16 = 8 := by
  have alt := triple_mod_eight hx hy same
  have h : 8 ∣ x+i := by
    by_contra bad
    have t : 8 ∣ y+i := by omega
    exact once_even (by omega : 2 ∣ x+i) (by omega) 2 (t.trans sq)
  have d : ¬16 ∣ y+j := fun dv =>
    once_even (by omega : 2 ∣ x+j) (by omega) 3 (dv.trans cube)
  omega

#print axioms triple_mod_eight
#print axioms crossed_square_cube
end ErdosWoods.Three.Benelux
