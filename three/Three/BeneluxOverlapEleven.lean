import Three.BeneluxOverlapSmall

/-!
# A prime at least eleven changes multiplicity parity

Modulo five, 2 and 7 are nonsquares. The surviving class pattern
from the pairwise restrictions excludes a multiple of five at every
position. This leaves the middle product a nonzero square modulo
five, contradicting its class 7.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Overlap

private theorem five {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    {i v u : ℕ} (hi : i = 0 ∨ i = 2)
    (center : (x+1)*(y+1)=7*v^2) (edge : (x+i)*(y+i)=2*u^2) : False := by
  have avoid (j : ℕ) (hj : j < 3) : ¬5 ∣ x+j := by
    intro h
    have hy := Nat.dvd_of_mem_primeFactors ((same j hj).subset
      (Nat.mem_primeFactors.mpr ⟨show Nat.Prime 5 by decide,h,by omega⟩))
    by_cases cj : j = 1
    · obtain ⟨t,q,_⟩ := residue (j:=i) hj (by omega) (by omega) (by decide) (by decide)
        h hy ((mul_comm _ _).trans edge.symm)
      exact (by decide : ∀ s : Fin 5, s.val^2%5 ≠ 2%5) t q
    · obtain ⟨t,q,_⟩ := residue (j:=1) hj (by omega) (by omega) (by decide) (by decide)
        h hy ((mul_comm _ _).trans center.symm)
      exact (by decide : ∀ s : Fin 5, s.val^2%5 ≠ 7%5) t q
  have also (j : ℕ) (hj : j < 3) : ¬5 ∣ y+j := by
    exact fun h => avoid j hj (Nat.dvd_of_mem_primeFactors ((same j hj).symm.subset
      (Nat.mem_primeFactors.mpr ⟨by decide,h,by omega⟩)))
  have ax : (x+1)%5 = 2 ∨ (x+1)%5 = 3 := by
    have := avoid 0 (by decide)
    have := avoid 1 (by decide)
    have := avoid 2 (by decide)
    omega
  have ay : (y+1)%5 = 2 ∨ (y+1)%5 = 3 := by
    have := also 0 (by decide)
    have := also 1 (by decide)
    have := also 2 (by decide)
    omega
  have m := congrArg (fun n : ℕ => n%5) center
  change (x+1)*(y+1)%5=7*v^2%5 at m
  rw [Nat.mul_mod, Nat.mul_mod 7, Nat.pow_mod] at m
  have h : ∀ r s t : Fin 5, (r.val=2 ∨ r.val=3) → (s.val=2 ∨ s.val=3) →
      r.val*s.val%5 ≠ 7%5*(t.val^2%5)%5 := by decide
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    ⟨_,Nat.mod_lt _ (by decide)⟩ ax ay m

theorem eleven {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors) :
    ∃ i < 3, ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧
      (x+i).factorization p % 2 ≠ (y+i).factorization p % 2 := by
  by_contra! bad
  obtain ⟨_,⟨v,hv⟩,edge⟩ := small_classes hx lt same bad
  rcases edge with ⟨_,w,hw⟩ | ⟨_,w,hw⟩
  · exact five (i:=2) hx lt same (.inr rfl) hv hw
  · exact five (i:=0) hx lt same (.inl rfl) hv hw

#print axioms eleven
end ErdosWoods.Three.Benelux.Overlap
