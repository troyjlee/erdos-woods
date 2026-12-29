import Three.BeneluxScoreResidue

/-!
# Three distinct squarefree divisors attached to a multiplier

If all three smaller entries divide, take the squarefree parts of the
three quotients. Each class must represent 1 modulo the odd part of s.
The two exterior classes divide s+1 and the center class divides s-2.
The Pell obstruction separates all three, even when a class is 1.
The quotient formulas also give residue tests at the center and at
the endpoint classes. For odd s the center class is 1 modulo 4.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

/-- A finite test on a divisor of N using only the multiplier. -/
def MultiplierClass (s N d : ℕ) : Prop :=
  Squarefree d ∧ d ∣ N ∧ ∃ z : ℕ, 2*d*z^2 ≡ 2 [MOD s]

private theorem extract_class {s N A : ℕ} (hn : 0 < N)
    (supp : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ N)
    (mod : 2*A ≡ 2 [MOD s]) :
    ∃ d u : ℕ, A=u^2*d ∧ MultiplierClass s N d := by
  obtain ⟨u,d,e,sq⟩ := exists_sq_mul_squarefree A
  refine ⟨d,u,e.symm,sq,?_,u,?_⟩
  · rw [←Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff hn.ne']
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd : p ∣ A := e ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (u^2)
    exact pr.mem_primeFactors (supp p pr pd) hn.ne'
  rw [mul_assoc,mul_comm d,e]
  exact mod

private theorem separation {a b c d u v m n : ℕ}
    (ns : ¬ IsSquare (a*b*(c*d))) (left : b=a*(u^2*m)) (right : d=c*(v^2*n)) :
    m ≠ n := by
  rintro rfl
  exact ns ⟨a*u*c*v*m,by rw [left,right]; ring⟩

private theorem class_support {X Y d z : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sub : Y.primeFactors ⊆ X.primeFactors) (eq : Y = X*(z^2*d))
    (sf : Squarefree d) : d ∣ X := by
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff hx.ne']
  intro p hp
  apply sub
  apply (Nat.prime_of_mem_primeFactors hp).mem_primeFactors _ hy.ne'
  rw [eq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _) _

private theorem cross_residue {d z U s t M : ℕ}
    (h : U=z^2*d) (e : 2*U=2+s*t) (div : M ∣ t) :
    ∃ a : ℕ, 2*d*a^2 ≡ 2 [MOD M] := by
  refine ⟨z,?_⟩
  rw [mul_assoc,mul_comm d,←h,e]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div s)).add_left 2

private theorem odd_centre {x s V v b : ℕ} (hv : V=v^2*b)
    (h : 2*V=2+s*(x*(x+2))) (odd : s%2 = 1) : b%4 = 1 := by
  have even : 2 ∣ x := by
    have d : 2 ∣ s*(x*(x+2)) := by omega
    rcases Nat.prime_two.dvd_mul.mp d with t|t
    · omega
    rcases Nat.prime_two.dvd_mul.mp t with t|t <;> omega
  have d8 : 8 ∣ x*(x+2) := by
    rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with t|t
    · exact Nat.mul_dvd_mul t (show 2 ∣ x+2 by omega)
    exact Nat.mul_dvd_mul even t
  have m := dvd_mul_of_dvd_right d8 s
  have one : v^2*b%4 = 1 := by omega
  have sq : v^2%4 = 0 ∨ v^2%4 = 1 := by
    rw [Nat.pow_mod]
    have lt := Nat.mod_lt v (by decide : 0 < 4)
    interval_cases v%4 <;> decide
  rw [Nat.mul_mod] at one
  rcases sq with e|e <;> simp [e] at one
  exact one

theorem residue_classes {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (lo : 2 < s)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ a b c : ℕ, MultiplierClass s (s+1) a ∧ MultiplierClass s (s-2) b ∧
      MultiplierClass s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1 ∧
      (s%2 = 1 → b%4 = 1) ∧ (∃ z : ℕ, 2*a*z^2 ≡ 2 [MOD x+1]) ∧
      (∃ z : ℕ, 2*c*z^2 ≡ 2 [MOD x+1]) ∧ (∃ z : ℕ, 2*b*z^2 ≡ 2 [MOD a]) ∧
      (∃ z : ℕ, 2*b*z^2 ≡ 2 [MOD c]) := by
  obtain ⟨U,l⟩ := l
  obtain ⟨V,m⟩ := m
  obtain ⟨W,r⟩ := r
  have xp : 0 < x := by omega
  obtain ⟨_,_,cp,supp⟩ := endpoint_support xp lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2 + s*((x+1)*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left xp
    linarith only [e,l]
  have g : 2*W = 2 + s*(x*(x+1)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have h : 2*V = 2 + s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [e,m]
  have center (p : ℕ) (hp : p.Prime) (dp : p ∣ V) : p ∣ s-2 := by
    have dx : p ∣ x+1 := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+1 by rw [m];exact dvd_mul_of_dvd_right dp _) (by omega)))
    have sub : 2*V+(s-2) = s*(x+1)^2 := by
      have t : s-2+2=s := by omega
      linarith only [h,t]
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dp 2)).mpr
    rw [sub]
    exact dvd_mul_of_dvd_right (dvd_pow dx (by decide)) _
  obtain ⟨a,u,hu,ca⟩ := extract_class (N:=s+1) (s:=s) (A:=U) (by omega)
    (fun p hp dp => (supp p hp (dvd_mul_of_dvd_left dp W)).1) (by rw [f];simp [Nat.ModEq])
  obtain ⟨b,v,hv,cb⟩ := extract_class (s:=s) (by omega) center (by rw [h];simp [Nat.ModEq])
  obtain ⟨c,w,hw,cc⟩ := extract_class (N:=s+1) (s:=s) (A:=W) (by omega)
    (fun p hp dp => (supp p hp (dvd_mul_of_dvd_right dp U)).1) (by rw [g];simp [Nat.ModEq])
  have ac := (cp.of_dvd_left (show a ∣ U by rw [hu]; exact dvd_mul_left _ _)).of_dvd_right
    (show c ∣ W by rw [hw]; exact dvd_mul_left _ _)
  rw [hu] at l
  rw [hv] at m
  rw [hw] at r
  have da : a ∣ x := class_support xp (by omega) (same 0 (by decide)).symm.subset l ca.1
  have db := class_support (by omega) (by omega) (same 1 (by decide)).symm.subset m cb.1
  have dc := class_support (by omega) (by omega) (same 2 (by decide)).symm.subset r cc.1
  exact ⟨a,b,c,ca,cb,cc,
    separation (Overlap.positions xp lt same (i:=0) (j:=1) (by decide) (by decide)) l m,
    separation (Overlap.positions xp lt same (i:=1) (j:=2) (by decide) (by decide)) m r,
    separation (Overlap.positions xp lt same (i:=0) (j:=2) (by decide) (by decide)) l r,ac,db,
    odd_centre hv h,cross_residue hu f (dvd_mul_right _ _),cross_residue hw g (dvd_mul_left _ _),
    cross_residue hv h (dvd_mul_of_dvd_left da _),cross_residue hv h (dvd_mul_of_dvd_right dc _)⟩

#print axioms residue_classes

theorem multiplier_classes {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) (lo : 2 < s)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ a b c : ℕ, MultiplierClass s (s+1) a ∧ MultiplierClass s (s-2) b ∧
      MultiplierClass s (s+1) c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ b ∣ x+1 := by
  obtain ⟨a,b,c,ca,cb,cc,ab,bc,ac,co,db,_⟩ := residue_classes hx lt same l m r lo eq
  exact ⟨a,b,c,ca,cb,cc,ab,bc,ac,co,db⟩

#print axioms multiplier_classes

private theorem only_two {N d : ℕ} (val : MultiplierClass 123 N d)
    (alt : N = 124 ∨ N = 121) : d = 1 ∨ d = 31 := by
  obtain ⟨sf,div,z,h⟩ := val
  have lo := Nat.le_of_dvd (by omega : 0 < N) div
  have f : ¬4 ∣ d := fun t => (by decide : ¬IsUnit (2:ℕ)) (sf 2 t)
  have g : ¬121 ∣ d := fun t => (by decide : ¬IsUnit (11:ℕ)) (sf 11 t)
  have m : 2*d*(z%3)^2 ≡ 2 [MOD 3] := by
    have e : z%3 ≡ z [MOD 3] := Nat.mod_mod _ _
    exact ((e.pow 2).mul_left _).trans (h.of_dvd (by decide : 3 ∣ 123))
  have cut : ∀ a : Fin 125, (a.val ∣ 124 ∨ a.val ∣ 121) → ¬4 ∣ a.val → ¬121 ∣ a.val →
      ∀ u : Fin 3, 2*a.val*u.val^2 ≡ 2 [MOD 3] → a.val = 1 ∨ a.val = 31 := by
    decide +kernel
  exact cut ⟨d,by omega⟩ (by rcases alt with rfl|rfl; exact .inl div;exact .inr div)
    f g ⟨z%3,Nat.mod_lt _ (by decide)⟩ m

/-- At 123 all three classes must lie in {1,31}. -/
theorem one_twenty_three {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*123) : False := by
  obtain ⟨a,b,c,ca,cb,cc,ab,bc,ac,_⟩ := multiplier_classes hx lt same l m r (by decide) eq
  have u := only_two ca (.inl rfl)
  have v := only_two cb (.inr rfl)
  have w := only_two cc (.inl rfl)
  omega

#print axioms one_twenty_three
end ErdosWoods.Three.Benelux.Shared
