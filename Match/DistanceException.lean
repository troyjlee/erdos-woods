import Match.AdjacentNecessary

/-! # The exceptional center 4304

The quotient 2^60 satisfies the center congruence and the height test.
Its right endpoint introduces a prime missing from 4305.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 500
namespace ErdosWoods.Three

private theorem survivor :
    ∀ a ∈ List.range 61, ∀ b ∈ List.range 8,
      (2^a*269^b)^5 < 2^147*4304^13 →
      2^a*269^b % (4304^2-1) = 1 → 36≤a → 2^a*269^b = 2^60 := by
  decide +kernel

theorem not_4304 {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (bad : x+1=4304) : False := by
  obtain ⟨a,b,v,h,_,per,_,jump⟩ := adjacent_necessary lt same div
    (by decide +kernel : Nat.Prime 269) (by decide : 0<4)
    (show x+1=2^4*269^1 by omega) (by decide) (by decide : 0<1)
  rw [bad] at v h per
  have ab : a<61 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (2^a)
      (by positivity : 0<269^b)) _).trans_lt (h.trans_le (by decide))
  have bb : b<8 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<269)).mp
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (269^b)
      (by positivity : 0<2^a)) _).trans_lt (h.trans_le (by decide))
  have rem : 2^a*269^b % (4304^2-1) = 1 :=
    Eq.trans per (by decide : 1%(4304^2-1) = 1)
  have only := survivor a (List.mem_range.mpr ab) b (List.mem_range.mpr bb) h rem (by omega)
  rw [only] at v
  have hp : Nat.Prime 2423 := by decide +kernel
  have big : 2423∣y+2 := by omega
  have tiny := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
    (hp.mem_primeFactors big (by omega)))
  omega

#print axioms not_4304
end ErdosWoods.Three
