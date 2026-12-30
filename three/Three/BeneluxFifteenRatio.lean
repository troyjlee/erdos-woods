import Three.BeneluxFourteenZero

/-!
# A seventh-power divisor under the center fifteenth-power cap

Write t = s−2. If V divides X¹⁴, then V divides t⁷ and the complementary
factor r satisfies 2r + 256 = hs. A common divisor of r and t therefore
divides 2h − 256. This difference cannot vanish by the consecutive
squares argument for the fourteenth power. Since r divides gcd(r,t)⁷,
we obtain a sixth-power bound on s in terms of h.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Fifteen

theorem ratio {X V s t : ℕ} (lo : 1155≤s) (te : t+2=s)
    (form : 2*V+t=s*X^2) (dvd : V∣X^14) :
    ∃ r h : ℕ, r*V=t^7 ∧ 2*r+256=s*h ∧ 0<h ∧ h≠128 ∧
      r≤(t.gcd r)^7 ∧ (t.gcd r)∣(2*h-256) ∧ (t.gcd r)∣(256-2*h) := by
  have tp : 0<t := by omega
  have dt : V.gcd (X^2) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have dv : V ∣ t^7 := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd dt 7)
    rw [←Nat.pow_gcd_pow,←pow_mul]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) dvd
  obtain ⟨r,q⟩ := dv
  have cm : s ∣ 2*r+256 := by
    have a : 2*V ≡ 2 [MOD s] := by
      apply Nat.ModEq.add_right_cancel' t
      rw [form,add_comm 2,te]
      simp [Nat.ModEq]
    have b : t^2 ≡ 4 [MOD s] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨2-(t:ℤ),?_⟩
      rw [←te];push_cast;ring
    have c : 2*r ≡ t*128 [MOD s] := by
      calc
        _ ≡ 2*V*r [MOD s] := (a.mul_right _).symm
        _ = (t^2)^3*(t*2) := by rw [mul_assoc,q.symm];ring
        _ ≡ _ [MOD s] := by
          rw [show t*128=4^3*(t*2) by ring]
          exact (b.pow 3).mul_right _
    apply ((c.add_right 256).dvd_iff (dvd_refl s)).mpr
    exact ⟨128,by rw [←te];ring⟩
  obtain ⟨h,e⟩ := cm
  have hp := Nat.pos_of_mul_pos_left (e ▸ (by omega : 0<2*r+256) : 0<s*h)
  have ne : h≠128 := by
    rintro rfl
    apply Fourteen.zero (by omega) te form
    have w : r=64*t := by omega
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←pow_succ,show 6+1=7 by decide]
    linarith only [q,congrArg (fun n : ℕ => V*n) w]
  have rd : r∣(t.gcd r)^7 := by
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (q.symm ▸ dvd_mul_left r V) (dvd_pow_self r (by decide))
  have z : 2*r+256=t*h+2*h := by rw [e,←te,add_mul]
  have j := dvd_mul_of_dvd_right (Nat.gcd_dvd_right t r) 2
  have k := dvd_mul_of_dvd_left (Nat.gcd_dvd_left t r) h
  refine ⟨r,h,(mul_comm _ _).trans q.symm,e,hp,ne,
    Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ tp)) rd,?_,?_⟩
  · rw [show 2*h-256=2*r-t*h by omega]
    exact Nat.dvd_sub j k
  rw [show 256-2*h=t*h-2*r by omega]
  exact Nat.dvd_sub k j

#print axioms ratio
end ErdosWoods.Three.Benelux.Dividing.Fifteen
