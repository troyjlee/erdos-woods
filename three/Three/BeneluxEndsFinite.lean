import Three.BeneluxEndsCubic

/-!
# An explicit finite range for simultaneous tenth powers

A center above 32000 forces s ≤ 4000. At smaller X the only
multipliers above eight million have X below 5600 or s below X².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem estimate {X Y s a b : ℤ} (xp : 1000≤X) (sp : 1155≤s)
    (eq : 2*Y=2*X+s*X*(X^2-1)) (xa : X≤a) (sb : s≤b) :
    2*Y≤2*a+b*a*a^2 := by
  have t : 0≤s := by omega
  have z : 0≤X := by omega
  have o : 0≤X^2-1 := by nlinarith
  have u := mul_le_mul sb xa z (by omega)
  have v : X^2-1≤a^2 := le_trans (by omega : X^2-1≤X^2) (pow_le_pow_left₀ z xa 2)
  have h : 0≤b*a := mul_nonneg (by omega) (by omega)
  linarith only [mul_le_mul u v o h,xa,eq]

theorem finite {X Y s : ℤ} (xp : 1000≤X) (sp : 1155≤s)
    (eq : 2*Y=2*X+s*X*(X^2-1))
    (cap : s<600*X^2)
    (first : (100000000≤X^2 ∨ 31000000≤X^2 ∧ X^2≤s) → 8000000≤s → s^2<16*X^2)
    (second : 120000≤s → 120*s≤X^2 → s^2<16*X^2)
    (m : 4000≤s → X^2<40000*s)
    (u : 20000≤s → X^2<10000*s) (v : 100000≤s → X^2<8000*s) :
    (32000≤X → s<4000) ∧ (X<32000 → Y<2^71) := by
  have tolin (h : s^2<16*X^2) : s<4*X := by nlinarith
  constructor
  · intro big
    by_contra! bad
    have l : 1024000000≤X^2 := by nlinarith
    have i := m bad
    have j := u (by omega)
    have k := v (by omega)
    have lim : s<4*X := by
      rcases le_total s 8000000 with a|a
      · exact tolin (second (by omega) (by omega))
      exact tolin (first (.inl (by omega)) a)
    nlinarith only [big,lim,k]
  intro big
  by_cases low : s≤8000000
  · have := estimate xp sp eq (show X≤32000 by omega) low
    omega
  have miss : ¬(100000000≤X^2 ∨ 31000000≤X^2 ∧ X^2≤s) := by
    intro h
    have := tolin (first h (by omega))
    omega
  rcases lt_or_ge (X^2) 31000000 with a|a
  · have bound : X≤5600 := by nlinarith
    have := estimate xp sp eq bound (show s≤18600000000 by omega)
    omega
  have bound : X≤10000 := by
    have t : X^2<100000000 := by omega
    nlinarith
  have := estimate xp sp eq bound (show s≤100000000 by omega)
  omega

#print axioms finite
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
