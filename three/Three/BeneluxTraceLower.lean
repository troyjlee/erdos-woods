import Three.BeneluxTraceThirty

/-! # Combining the two odd-index constraints -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem IndexTest.lower {z b : ℤ} {n : ℕ} (test : IndexTest z (n+1))
    (sq : U z (n+1)-U z n=b^2) (big : 26≤n) (eight : ¬8∣n+1) :
    47≤n+1 := by
  have a := test.not_thirty_one sq
  have b := (orbit_other test.high test.ev big sq).1
  obtain ⟨u,v,w,_⟩ := test.forbidden
  have t5 : ¬5∣n+1 := fun h => test.one_mod_four (p:=5) (by decide) h (by decide) (by decide)
  have t13 : ¬13∣n+1 := fun h => test.one_mod_four (p:=13) (by decide) h (by decide) (by decide)
  have t17 : ¬17∣n+1 := fun h => test.one_mod_four (p:=17) (by decide) h (by decide) (by decide)
  have t29 : ¬29∣n+1 := fun h => test.one_mod_four (p:=29) (by decide) h (by decide) (by decide)
  have t37 : ¬37∣n+1 := fun h => test.one_mod_four (p:=37) (by decide) h (by decide) (by decide)
  have t41 : ¬41∣n+1 := fun h => test.one_mod_four (p:=41) (by decide) h (by decide) (by decide)
  have h7 : ¬14∣n+1 := fun h => (test.small_prime (p:=7) (by decide)
    (by omega) (by decide) (by decide)).1 (by omega)
  have h11 : ¬22∣n+1 := fun h => (test.small_prime (p:=11) (by decide)
    (by omega) (by decide) (by decide)).1 (by omega)
  have h19 : ¬38∣n+1 := fun h => (test.small_prime (p:=19) (by decide)
    (by omega) (by decide) (by decide)).1 (by omega)
  have h23 : ¬46∣n+1 := fun h => (test.small_prime (p:=23) (by decide)
    (by omega) (by decide) (by decide)).1 (by omega)
  by_contra! hn
  have ub : n≤45 := by omega
  interval_cases n <;> omega

#print axioms IndexTest.lower
end ErdosWoods.Three.Benelux.Vieta
