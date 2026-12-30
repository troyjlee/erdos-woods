import Three.BeneluxRegularFive

/-! # The trace t²+2 forces a second odd prime into the center -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Regular
open scoped NumberTheorySymbols

private theorem trace_product (t : ℕ) {k : ℕ} (ko : k%2=1) :
    ((pair t 1 k).1:ℤ)*(pair t 1 k).2 ≡ -3 [ZMOD ((t^2+2:ℕ):ℤ)] := by
  let T : ℤ := (t:ℤ)^2+2
  have p (j : ℕ) (a : ℤ × ℤ)
      (h : a= (((pair t 1 j).1:ℤ),((pair t 1 j).2:ℤ))) :
      ((pair t 1 (j+2)).1:ℤ) ≡ -a.1 [ZMOD T] ∧
      ((pair t 1 (j+2)).2:ℤ) ≡ -a.2 [ZMOD T] := by
    subst a
    rw [pair_step,pair_step t 1 j]
    simp only [Nat.cast_add,Nat.cast_mul]
    constructor
    · rw [Int.modEq_iff_dvd]
      refine ⟨-((pair t 1 j).1+(t:ℤ)*((pair t 1 j).2+(t:ℤ)*(pair t 1 j).1)),?_⟩
      unfold T;ring
    rw [Int.modEq_iff_dvd]
    refine ⟨-((pair t 1 j).2+(t:ℤ)*(pair t 1 j).1),?_⟩
    unfold T;ring
  obtain ⟨n,rfl⟩ : ∃ n,k=2*n+1 := ⟨k/2,by omega⟩
  clear ko
  push_cast
  induction n with
  | zero =>
    rw [Int.modEq_iff_dvd]
    refine ⟨-((t:ℤ)+2),?_⟩
    simp only [pair,Nat.cast_add,Nat.cast_one,Nat.cast_mul];ring
  | succ n ih =>
    rw [show 2*n.succ+1=2*n+1+2 by omega]
    obtain ⟨a,b⟩ := p (2*n+1) _ rfl
    exact (by simpa using (a.mul b) :
      ((pair t 1 (2*n+1+2)).1:ℤ)*(pair t 1 (2*n+1+2)).2 ≡
      ((pair t 1 (2*n+1)).1:ℤ)*(pair t 1 (2*n+1)).2 [ZMOD T]).trans ih

theorem trace_three {X t k : ℕ} (odd : t%2=1) (ko : k%2=1)
    (prod : (pair t 1 k).1*(pair t 1 k).2=X^2) : 3∣X := by
  have a := trace_product t ko
  rw [←Nat.cast_mul,prod,Nat.cast_pow] at a
  have b : (t^2+2)%2=1 := by rw [Nat.add_mod,Nat.pow_mod,odd]
  have c := jacobiSym.mod_left' (b:=t^2+2) a
  rw [jacobiSym.pow_left,jacobiSym.neg _ (Nat.odd_iff.mpr b),
    ZMod.χ₄_nat_eq_if_mod_four] at c
  by_contra n
  have neq : 3 ∣ t := by
    by_contra f
    have y : t^2+2 ≡ 0 [MOD 3] := by
      rcases (show t ≡ 1 [MOD 3] ∨ t ≡ 2 [MOD 3] by simp only [Nat.ModEq];omega)
        with h|h <;> exact ((h.pow 2).add_right 2).trans (by decide)
    have d := a.of_dvd (by exact_mod_cast Nat.modEq_zero_iff_dvd.mp y :
      (3:ℤ) ∣ ((t^2+2:ℕ):ℤ))
    have v := Int.modEq_zero_iff_dvd.mp (d.trans (by decide : (-3:ℤ) ≡ 0 [ZMOD 3]))
    exact n (Nat.prime_three.dvd_of_dvd_pow (by exact_mod_cast v : 3∣X^2))
  have e : t^2+2 ≡ 2 [MOD 3] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr neq).pow 2).add_right 2
  have j := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr e)
  rw [Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight] at j
  have q := jacobiSym.quadratic_reciprocity_if (by decide : 3%2=1) b
  rw [Nat.cast_ofNat,j] at q
  rw [←q] at c
  have := sq_nonneg J((X:ℤ) | (t^2+2))
  norm_num at c
  split_ifs at c <;> omega

#print axioms trace_three
end ErdosWoods.Three.Benelux.Regular
