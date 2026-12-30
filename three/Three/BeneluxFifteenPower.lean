import Three.BeneluxFifteenRatio

/-! # Bounding the center quotient under the fifteenth-power cap -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Dividing.Fifteen

private theorem step {h s t r : ℕ} (big : 2^59≤s)
    (eq : 2*r+256=s*h) (hp : 0<h) (ne : h≠128)
    (le : r≤(t.gcd r)^7) (d : t.gcd r∣2*h-256)
    (d' : t.gcd r∣256-2*h) : s≤512*h^6 := by
  have ub : s≤2*r+256 := by
    rw [eq]
    exact Nat.le_mul_of_pos_right _ hp
  have high : 128<h := by
    by_contra! sm
    have z := (le.trans (Nat.pow_le_pow_left
      ((Nat.le_of_dvd (by omega) d').trans (Nat.sub_le 256 _)) _))
    omega
  have f := le.trans (Nat.pow_le_pow_left
    ((Nat.le_of_dvd (by omega) d).trans (Nat.sub_le _ _)) _)
  apply le_of_mul_le_mul_right _ hp
  calc
    s*h = 2*r+256 := eq.symm
    _ ≤ 4*r := by omega
    _ ≤ 4*(2*h)^7 := Nat.mul_le_mul_left _ f
    _ = _ := by ring

theorem power {X V s : ℕ} (high : 2^210≤X) (lo : 1155≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^14) :
    V^6 < 65536*s^35 := by
  let t := s-2
  have te : t+2=s := by unfold t;omega
  have xp : 1≤X^2 := Nat.one_le_pow _ _ (by omega)
  have form : 2*V+t=s*X^2 := by
    linarith only [v,te,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel xp)]
  obtain ⟨r,h,e,eq,hp,ne,le,d,d'⟩ := ratio lo te form dvd
  have vp : 0<V := by omega
  have big : 2^59≤s := by
    by_contra! sm
    have x : X^2≤V := by
      linarith only [v,Nat.mul_le_mul_right (X^2-1) (show 2≤s by omega),Nat.sub_add_cancel xp]
    have a := (Nat.pow_le_pow_left high 2).trans (x.trans
      ((Nat.le_of_dvd (show 0<t^7 by exact Nat.pow_pos (by omega))
        (Dvd.intro_left r e)).trans (Nat.pow_le_pow_left (show t≤2^59 by omega) 7)))
    exact (by decide +kernel : ¬ ((2:ℕ)^210)^2≤(2^59)^7) a
  have sh := step big eq hp ne le d d'
  have cmp : 100*(h*V) < 201*s^6 := by
    have u := Nat.le_mul_of_pos_right s hp
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    calc
      _ = (100*(s*h))*V := by ring
      _ < (201*r)*V := Nat.mul_lt_mul_of_pos_right (by omega) vp
      _ = 201*t^7 := by rw [mul_assoc,e]
      _ ≤ 201*s^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have b := Nat.pow_lt_pow_left cmp (by decide : 6≠0)
  rw [mul_pow,mul_pow,mul_pow,←pow_mul] at b
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^6*s))
  calc
    _ ≤ (100^6*(512*h^6))*V^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sh)
    _ = 512*(100^6*(h^6*V^6)) := by ring
    _ < 512*(201^6*s^36) := Nat.mul_lt_mul_of_pos_left b (by decide)
    _ = (512*201^6)*s^36 := by ring
    _ ≤ (100^6*65536)*s^36 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

#print axioms power
end ErdosWoods.Three.Benelux.Dividing.Fifteen
