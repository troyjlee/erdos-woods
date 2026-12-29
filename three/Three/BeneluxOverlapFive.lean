import Three.BeneluxOverlapSingle

/-!
# Modulo five at the endpoints and the exceptional column

When five misses the gap, both endpoint products are nonsquares.
In the single-prime case, this places the square in the middle.
When five divides the gap, it divides the twice-square entries.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Overlap
variable {x y : ℕ}

/-- A multiple of five in the triples would force agreement modulo five.
Otherwise both starts are 1 or 2 modulo five. -/
theorem five_apart (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (miss : ¬5 ∣ y-x) : x%5=1 ∧ y%5=2 ∨ x%5=2 ∧ y%5=1 := by
  have h0 := same_div hx (hx.trans lt) same (j:=0) (by decide) (by decide : Nat.Prime 5)
  have h1 := same_div hx (hx.trans lt) same (j:=1) (by decide) (by decide : Nat.Prime 5)
  have h2 := same_div hx (hx.trans lt) same (j:=2) (by decide) (by decide : Nat.Prime 5)
  omega

theorem five_gap {i : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (hi : i=0 ∨ i=2) (s : IsSquare ((x+i)*(y+i))) : 5 ∣ y-x := by
  by_contra bad
  have xy := five_apart hx lt same bad
  obtain ⟨n,e⟩ := s
  have m := congrArg (fun a : ℕ => a%5) e
  change (x+i)*(y+i)%5 = n*n%5 at m
  rw [Nat.mul_mod,Nat.mul_mod n] at m
  have pair : ((x+i)%5=1 ∧ (y+i)%5=2) ∨ ((x+i)%5=2 ∧ (y+i)%5=1) ∨
      ((x+i)%5=3 ∧ (y+i)%5=4) ∨ ((x+i)%5=4 ∧ (y+i)%5=3) := by omega
  have t : n%5*(n%5)%5=2 := by
    rw [←m]
    rcases pair with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact (by decide : ∀ u : Fin 5, u.val*u.val%5 ≠ 2) ⟨n%5,by omega⟩ t

theorem five_twice {j b : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (hj : j < 3) (e : b^2*2=(x+j)*(y+j)) (gap : 5 ∣ y-x) :
    30 ∣ x+j ∧ 30 ∣ y+j := by
  have hy := hx.trans lt
  have f := (two_constraint hx hy same hj e).1
  have g := (two_constraint hy hx (fun t ht => (same t ht).symm) hj
    (e.trans (mul_comm _ _))).1
  have w := congrArg (fun z : ℕ => z%5) e
  change b^2*2%5=(x+j)*(y+j)%5 at w
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod (x+j),show (y+j)%5=(x+j)%5 by omega] at w
  have h : ∀ a c : Fin 5, a.val^2%5*(2%5)%5=c.val*c.val%5 → c.val=0 := by decide
  have r : (x+j)%5=0 := h ⟨b%5,by omega⟩ ⟨(x+j)%5,by omega⟩ w
  omega

/-- In the single-prime case, if five divides the gap then all its
multiples occur in the twice-square column. The remaining prime
must be a square modulo five. -/
theorem five_single {p : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (one : Only x y p) (gap : 5 ∣ y-x) :
    (p%5=1 ∨ p%5=4) ∧ (x%8=y%8 → 241 ≤ p) ∧
    ∃ j < 3, 30 ∣ x+j ∧ 30 ∣ y+j ∧ ∃ b : ℕ, b^2*2=(x+j)*(y+j) := by
  obtain ⟨hp,i,j,k,a,b,c,hi,hj,hk,ij,ik,jk,ea,eb,ec,alt⟩ := single hx lt same one
  obtain ⟨f,g⟩ := five_twice hx lt same hj eb gap
  obtain ⟨t,h,ne⟩ := residue hj hk jk (by decide : Nat.Prime 5) (by decide)
    (dvd_trans (by decide : 5 ∣ 30) f) (dvd_trans (by decide : 5 ∣ 30) g) ec
  have q : p%5=1 ∨ p%5=4 := by
    rw [←h] at ne ⊢
    exact (by decide : ∀ s : Fin 5, s.val^2%5 ≠ 0 → s.val^2%5 = 1 ∨ s.val^2%5 = 4) t ne
  refine ⟨q,?_,j,hj,f,g,b,eb⟩
  intro same8
  have mod : p%24=1 := by omega
  by_contra! small
  have tab : ∀ n : Fin 241, n.val%24=1 → n.val%5=1 ∨ n.val%5=4 →
      ¬ n.val.Prime := by decide +kernel
  exact tab ⟨p,small⟩ mod q hp

theorem five_alternative {p : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (one : Only x y p) :
    (x%8 = y%8 ∧ ¬5 ∣ y-x ∧ IsSquare ((x+1)*(y+1))) ∨
    (5 ∣ y-x ∧ (p%5=1 ∨ p%5=4) ∧ (x%8=y%8 → 241 ≤ p) ∧
      ∃ j < 3, 30 ∣ x+j ∧ 30 ∣ y+j ∧ ∃ b : ℕ, b^2*2=(x+j)*(y+j)) := by
  by_cases hit : 5 ∣ y-x
  · exact .inr ⟨hit,five_single hx lt same one hit⟩
  obtain ⟨hp,i,j,k,a,b,c,hi,hj,hk,ij,ik,jk,ea,eb,ec,alt⟩ := single hx lt same one
  have s : IsSquare ((x+i)*(y+i)) := ⟨a, by rw [←ea,pow_two]⟩
  have ii : i=1 := by
    by_contra bad
    exact hit (five_gap hx lt same (by omega) s)
  subst i
  exact .inl ⟨by omega,hit,s⟩

#print axioms five_gap
#print axioms five_alternative
end ErdosWoods.Three.Benelux.Overlap
