import Three.BeneluxOverlapResidue
import Three.BeneluxTripleParity

/-! # The only possible small square classes of matching triples -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace ErdosWoods.Three.Benelux.Overlap

private def pool := [1,2,3,5,6,7,10,14,15,21,30,35,42,70,105,210]

private theorem in_pool {d : ℕ} (h : d ∣ 210) : d ∈ pool := by
  have tab : ∀ z : Fin 211, z.val ∣ 210 → z.val ∈ pool := by decide +kernel
  exact tab ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

private theorem finite_classes :
    ∀ a ∈ pool, ∀ b ∈ pool, ∀ c ∈ pool, a ≠ b → a ≠ c → b ≠ c →
    passes a b → passes b a → passes a c → passes c a → passes b c → passes c b →
    (a%3=1 ∨ b%3=1) → (a%3=1 ∨ c%3=1) → (b%3=1 ∨ c%3=1) →
    ¬(a%4=1 ∧ b%4=1 ∨ a%4=1 ∧ c%4=1 ∨ b%4=1 ∧ c%4=1) ∧
    (b%8=7 → b=7 ∧ (a=1 ∧ c=2 ∨ a=2 ∧ c=1)) := by decide +kernel

private theorem representative {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (h : ∀ p : ℕ, p.Prime → 11 ≤ p → X.factorization p % 2 = Y.factorization p % 2) :
    ∃ d ∈ pool, ∃ b : ℕ, b^2*d = X*Y := by
  obtain ⟨b,d,ex,sf⟩ := exists_sq_mul_squarefree (X*Y)
  refine ⟨d,in_pool ?_,b,ex⟩
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff (by decide)]
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have small : p < 11 := by
    by_contra! big
    have f := h p pr big
    have g := congrArg (fun n : ℕ => n.factorization p) ex
    have bn : b ≠ 0 := by intro e; simp [e,hx.ne',hy.ne'] at ex
    change (b^2*d).factorization p = (X*Y).factorization p at g
    rw [Nat.factorization_mul (by positivity) sf.ne_zero,
      Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_one_of_squarefree sf pr (Nat.dvd_of_mem_primeFactors hp)] at g
    simp only [Finsupp.smul_apply,smul_eq_mul] at g
    omega
  have tab : ∀ p : Fin 11, p.val.Prime → p.val ∣ 210 := by decide
  exact Nat.mem_primeFactors.mpr ⟨pr,tab ⟨p,small⟩ pr,by decide⟩

private theorem at_three {x y i a d : ℕ} (same : x%3 = y%3)
    (eq : d^2*a = (x+i)*(y+i)) : (x+i)%3=0 ∨ a%3=1 := by
  have h := congrArg (fun n : ℕ => n%3) eq
  change d^2*a%3 = (x+i)*(y+i)%3 at h
  have u : (x+i)%3 = (y+i)%3 := (show x ≡ y [MOD 3] from same).add_right _
  rw [Nat.mul_mod, Nat.pow_mod, Nat.mul_mod (x+i), ←u] at h
  have t : ∀ d a X : Fin 3, d.val^2%3*a.val%3 = X.val*X.val%3 →
      X.val=0 ∨ a.val=1 := by decide
  exact t ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    ⟨_,Nat.mod_lt _ (by decide)⟩ h

private theorem at_two {x y d a : ℕ} (ha : a ∈ pool) (eq : d^2*a = x*y) :
    (x%8=y%8 → ¬4 ∣ x → a%4=1) ∧
    (x%8*(y%8)%8=7 → a%8=7) := by
  have h := congrArg (fun n : ℕ => n%16) eq
  change d^2*a%16 = x*y%16 at h
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod x] at h
  have u : ∀ d a z : Fin 16, ¬4 ∣ a.val → d.val^2%16*a.val%16=z.val →
      (z.val%4=1 ∨ z.val=4 → a.val%4=1) ∧ (z.val%8=7 → a.val%8=7) := by decide +kernel
  have good := (by decide : ∀ a ∈ pool, ¬4 ∣ a) a ha
  have v := u ⟨d%16,by omega⟩ ⟨a%16,by omega⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ (by change ¬4 ∣ a%16; omega) h
  have w : ∀ i j : Fin 16, (i.val%8=j.val%8 → ¬4 ∣ i.val →
      (i.val*j.val%16)%4=1 ∨ i.val*j.val%16=4) ∧
      (i.val%8*(j.val%8)%8=7 → (i.val*j.val%16)%8=7) := by decide +kernel
  have q := w ⟨x%16,by omega⟩ ⟨y%16,by omega⟩
  simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 16 by decide),
    Nat.mod_mod_of_dvd _ (show 8 ∣ 16 by decide)] at v q
  exact ⟨fun h e => v.1 (q.1 h (by omega)), fun e => v.2 (q.2 e)⟩


private theorem distinct {x y i j a b u v : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (ij : i < j) (hj : j < 3)
    (e : u^2*a = (x+i)*(y+i)) (f : v^2*b = (x+j)*(y+j)) : a ≠ b := by
  rintro rfl
  apply positions hx lt same ij hj
  exact ⟨u*v*a, by rw [←e,←f];ring⟩

/-- If no multiplicity changes parity above 7, crossing is forced,
the middle product is seven times a square, and the two endpoint
products are a square and twice a square in some order. -/
theorem small_classes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (small : ∀ i < 3, ∀ p : ℕ, p.Prime → 11 ≤ p →
      (x+i).factorization p % 2 = (y+i).factorization p % 2) :
    x%8 ≠ y%8 ∧ (∃ v : ℕ, (x+1)*(y+1) = 7*v^2) ∧
    ((IsSquare (x*y) ∧ ∃ w : ℕ, (x+2)*(y+2) = 2*w^2) ∨
     (IsSquare ((x+2)*(y+2)) ∧ ∃ u : ℕ, x*y = 2*u^2)) := by
  have hy := hx.trans lt
  obtain ⟨a,ha,u,eu⟩ := representative hx hy (small 0 (by decide))
  obtain ⟨b,hb,v,ev⟩ := representative (Nat.succ_pos _) (Nat.succ_pos _) (small 1 (by decide))
  obtain ⟨c,hc,w,ew⟩ := representative (by omega) (by omega) (small 2 (by decide))
  have t : x%3=y%3 := by
    have eq (i : ℕ) (hi : i < 3) : 3 ∣ x+i ↔ 3 ∣ y+i := by
      exact ⟨fun z => Nat.dvd_of_mem_primeFactors ((same i hi).subset
        (Nat.mem_primeFactors.mpr ⟨by decide,z,by omega⟩)), fun z =>
        Nat.dvd_of_mem_primeFactors ((same i hi).symm.subset
          (Nat.mem_primeFactors.mpr ⟨by decide,z,by omega⟩))⟩
    have := eq 0 (by decide)
    have := eq 1 (by decide)
    omega
  have d₀ := at_three (i:=0) t eu
  have d₁ := at_three (i:=1) t ev
  have d₂ := at_three (i:=2) t ew
  have r := finite_classes a ha b hb c hc
    (distinct (i:=0) (j:=1) hx lt same (by decide) (by decide) eu ev)
    (distinct (i:=0) (j:=2) hx lt same (by decide) (by decide) eu ew)
    (distinct (i:=1) (j:=2) hx lt same (by decide) (by decide) ev ew)
    (passed (i:=0) (j:=1) hx lt same (by decide) (by decide) (by decide) eu ev)
    (passed (i:=1) (j:=0) hx lt same (by decide) (by decide) (by decide) ev eu)
    (passed (i:=0) (j:=2) hx lt same (by decide) (by decide) (by decide) eu ew)
    (passed (i:=2) (j:=0) hx lt same (by decide) (by decide) (by decide) ew eu)
    (passed (i:=1) (j:=2) hx lt same (by decide) (by decide) (by decide) ev ew)
    (passed (i:=2) (j:=1) hx lt same (by decide) (by decide) (by decide) ew ev)
    (by omega) (by omega) (by omega)
  have s₀ := at_two ha eu
  have s₁ := at_two hb ev
  have s₂ := at_two hc ew
  have cross : x%8 ≠ y%8 := by
    intro h
    have a₀ := s₀.1 h
    have a₁ := s₁.1 (by omega)
    have a₂ := s₂.1 (by omega)
    exact r.1 (by omega)
  have mod := triple_mod_eight hx hy same
  have z : (x+1)%8*((y+1)%8)%8=7 := by
    rcases mod with m|m|m
    · contradiction
    · rw [show (x+1)%8 = 1 by omega,show (y+1)%8=7 by omega]
    · rw [show (x+1)%8 = 7 by omega,show (y+1)%8=1 by omega]
  obtain ⟨rfl,two⟩ := r.2 (s₁.2 z)
  refine ⟨cross,⟨v,by rw [←ev,mul_comm]⟩,?_⟩
  rcases two with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨⟨u,by rw [←eu,mul_one,pow_two]⟩,w,by rw [←ew,mul_comm]⟩
  · exact .inr ⟨⟨w,by rw [←ew,mul_one,pow_two]⟩,u,by rw [←eu,mul_comm]⟩

#print axioms small_classes
end ErdosWoods.Three.Benelux.Overlap
