import Three.BeneluxScoreClasses

/-!
# Pigeonhole exclusions at two consecutive multipliers

Only the classes 1 and 19 remain at multiplier 170, and 1 and 43
at multiplier 171. In each case three distinct classes are required.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem represent {s N d p : ℕ} (h : MultiplierClass s N d)
    (hp : 0 < p) (dv : p ∣ s) : ∃ i : Fin p, 2*d*i.val^2 ≡ 2 [MOD p] := by
  obtain ⟨z,m⟩ := h.2.2
  have r : z%p ≡ z [MOD p] := Nat.mod_mod _ _
  exact ⟨⟨z%p,Nat.mod_lt _ hp⟩,((r.pow 2).mul_left _).trans (m.of_dvd dv)⟩

private theorem at170 {N d : ℕ} (h : MultiplierClass 170 N d)
    (alt : N=171 ∨ (N=168 ∧ ¬3 ∣ d)) : d=1 ∨ d=19 := by
  have div := h.2.1
  have lo := Nat.le_of_dvd (by omega : 0 < N) div
  have f : ¬4 ∣ d := fun t => (by decide : ¬IsUnit (2:ℕ)) (h.1 2 t)
  have g : ¬9 ∣ d := fun t => (by decide : ¬IsUnit (3:ℕ)) (h.1 3 t)
  have cut : ∀ a : Fin 172, (a.val ∣ 171 ∨ (a.val ∣ 168 ∧ ¬3 ∣ a.val)) →
      ¬4 ∣ a.val → ¬9 ∣ a.val →
      (∃ i : Fin 5, 2*a.val*i.val^2 ≡ 2 [MOD 5]) →
      (∃ j : Fin 17, 2*a.val*j.val^2 ≡ 2 [MOD 17]) → a.val=1 ∨ a.val=19 := by
    decide +kernel
  exact cut ⟨d,by omega⟩ (by rcases alt with rfl|⟨rfl,r⟩; exact .inl div; exact .inr ⟨div,r⟩)
    f g (represent h (by decide) (by decide)) (represent h (by decide) (by decide))

private theorem at171 {N d : ℕ} (h : MultiplierClass 171 N d)
    (alt : N=172 ∨ N=169) : d=1 ∨ d=43 := by
  have div := h.2.1
  have lo := Nat.le_of_dvd (by omega : 0 < N) div
  have f : ¬4 ∣ d := fun t => (by decide : ¬IsUnit (2:ℕ)) (h.1 2 t)
  have g : ¬169 ∣ d := fun t => (by decide : ¬IsUnit (13:ℕ)) (h.1 13 t)
  have cut : ∀ a : Fin 173, (a.val ∣ 172 ∨ a.val ∣ 169) → ¬4 ∣ a.val → ¬169 ∣ a.val →
      (∃ i : Fin 3, 2*a.val*i.val^2 ≡ 2 [MOD 3]) →
      (∃ j : Fin 19, 2*a.val*j.val^2 ≡ 2 [MOD 19]) → a.val=1 ∨ a.val=43 := by
    decide +kernel
  exact cut ⟨d,by omega⟩ (by rcases alt with rfl|rfl; exact .inl div; exact .inr div)
    f g (represent h (by decide) (by decide)) (represent h (by decide) (by decide))

theorem consecutive_multipliers {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) (lo : 170 ≤ s) : 172 ≤ s := by
  obtain ⟨a,b,c,ca,cb,cc,ab,bc,ac,_,db⟩ := multiplier_classes hx lt same l m r (by omega) eq
  by_contra! high
  rcases (show s=170 ∨ s=171 by omega) with rfl|rfl
  · obtain ⟨u,v,hu,hv,ne,du,dv,nu,nv⟩ := endpoint_primes hx lt same l r eq
    have nd : ¬ 3 ∣ x+1 := by
      intro d
      have unique {p : ℕ} (hp : p.Prime) (pdiv : p ∣ 170+1) (no : ¬p ∣ x+1) : p=19 := by
        rw [show 170+1=3^2*19 by decide] at pdiv
        have hd := (hp.dvd_mul.mp pdiv).resolve_left (fun e => no ((hp.dvd_of_dvd_pow e).trans d))
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp hd
      exact ne ((unique hu du nu).trans (unique hv dv nv).symm)
    have u' := at170 ca (.inl rfl)
    have v' := at170 cb (.inr ⟨rfl,fun h => nd (h.trans db)⟩)
    have w' := at170 cc (.inl rfl)
    omega
  have u := at171 ca (.inl rfl)
  have v := at171 cb (.inr rfl)
  have w := at171 cc (.inl rfl)
  omega

#print axioms consecutive_multipliers
end ErdosWoods.Three.Benelux.Shared
