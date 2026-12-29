import Three.BeneluxOverlapStable

/-!
# The remaining square class

When only one column has odd multiplicity changes at odd primes,
its squarefree class is 1 modulo 24 in the aligned case and 7 modulo
24 in the crossed case. In the latter case it is the middle column.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Overlap

private theorem four {x y b : ℕ} (aligned : x%8=y%8) (eq : b^2*2=x*y) :
    4 ∣ x := by
  have h := congrArg (fun n : ℕ => n%8) eq
  change b^2*2%8=x*y%8 at h
  rw [Nat.mul_mod, Nat.pow_mod, Nat.mul_mod x, ←aligned] at h
  have t : ∀ a c : Fin 8, a.val^2%8*(2%8)%8 = c.val*c.val%8 → 4 ∣ c.val := by decide
  have u : 4 ∣ x%8 := t ⟨b%8,by omega⟩ ⟨x%8,by omega⟩ h
  omega

private theorem low {x y b d : ℕ} (aligned : x%8=y%8) (hx : ¬4 ∣ x)
    (sf : Squarefree d) (eq : b^2*d=x*y) : d%4=1 := by
  have h := congrArg (fun n : ℕ => n%16) eq
  change b^2*d%16=x*y%16 at h
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod x] at h
  have t : ∀ a c e : Fin 16, (a.val^2%16*(c.val)%16=e.val) →
      (e.val%4=1 ∨ e.val=4) → ¬4 ∣ c.val → c.val%4=1 := by decide +kernel
  have w : ∀ a c : Fin 16, a.val%8=c.val%8 → ¬4 ∣ a.val →
      (a.val*c.val%16)%4 = 1 ∨ a.val*c.val%16=4 := by decide +kernel
  have u := w ⟨x%16,by omega⟩ ⟨y%16,by omega⟩
  have ud : ¬4 ∣ d := fun z => Nat.prime_two.not_isUnit (sf 2 z)
  have f : d%16%4=1 := t ⟨b%16,by omega⟩ ⟨d%16,by omega⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ h
    (u (by change x%16%8=y%16%8;omega) (by change ¬4 ∣ x%16;omega))
    (by change ¬4 ∣ d%16;omega)
  omega

private theorem crossed_middle {x y b d : ℕ}
    (alt : x%8=0 ∧ y%8=6 ∨ x%8=6 ∧ y%8=0) (eq : b^2*d=(x+1)*(y+1)) :
    d%8=7 := by
  have h := congrArg (fun n : ℕ => n%8) eq
  change b^2*d%8=(x+1)*(y+1)%8 at h
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod (x+1)] at h
  have z : (x+1)%8*((y+1)%8)%8 = 7 := by
    rcases alt with a|a
    · rw [show (x+1)%8=1 by omega,show (y+1)%8=7 by omega]
    · rw [show (x+1)%8=7 by omega,show (y+1)%8=1 by omega]
  have u : ∀ a c : Fin 8, a.val^2%8*c.val%8=7 → c.val=7 := by decide
  exact u ⟨b%8,by omega⟩ ⟨d%8,by omega⟩ (h.trans z)

theorem remaining {x y i j k a b c d : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ t < 3, (x+t).primeFactors = (y+t).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sq : a^2=(x+i)*(y+i)) (twice : b^2*2=(x+j)*(y+j))
    (eq : c^2*d=(x+k)*(y+k)) (sf : Squarefree d) :
    (x%8 = y%8 ∧ d%24 = 1) ∨ (x%8 ≠ y%8 ∧ k=1 ∧ d%24=7) := by
  have hy := hx.trans lt
  have t := (two_constraint hx hy same hj twice).1
  have m : 3 ∣ x+j := (by decide : 3 ∣ 6).trans t
  obtain ⟨r,h,z⟩ := residue hj hk jk Nat.prime_three (by decide) m
    ((same_div hx hy same hj Nat.prime_three).mp m) eq
  have three : d%3=1 := by
    rw [←h] at z ⊢
    exact (by decide : ∀ w : Fin 3, w.val^2%3≠0 → w.val^2%3=1) r z
  rcases triple_mod_eight hx hy same with s|alt
  · have f := four (by omega) twice
    have h4 := low (by omega) (by omega) sf eq
    have h8 : d%8=1 ∨ d%8=7 := by
      apply odd_residue (by omega)
      intro p hp g pd
      have dp : p ∣ (x+k)*(y+k) := eq ▸ dvd_mul_of_dvd_right pd _
      exact split_two hx hy same hj twice hk jk.symm hp g
        ((hp.dvd_mul.mp dp).elim id (same_div hx hy same hk hp).mpr)
    exact .inl ⟨s,by omega⟩
  · have ni : i ≠ 1 := by
      rintro rfl
      have t := crossed_middle (d:=1) alt (by rw [mul_one,sq])
      omega
    have nj : j ≠ 1 := by
      rintro rfl
      have t := crossed_middle alt twice
      omega
    have u : k=1 := by omega
    subst k
    have q := crossed_middle alt eq
    exact .inr ⟨by omega,rfl,by omega⟩

#print axioms remaining
end ErdosWoods.Three.Benelux.Overlap
