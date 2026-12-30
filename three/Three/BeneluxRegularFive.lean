import Three.BeneluxRegularSymbol

/-! # The center must absorb five in the even-center regular branch

Modulo T the endpoint product M equals 5+2tR⁴. Reciprocity forces the
factor 5 into t if it does not occur in the center. But the coefficient
of T is then itself divisible by 5, so division by 5 gives a second
reciprocity test of the opposite sign.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Regular

private theorem unit_fourth {u : ℤ} (h : ¬ 5∣u) : u^4 ≡ 1 [ZMOD 5] := by
  rcases (show u ≡ 1 [ZMOD 5] ∨ u ≡ 2 [ZMOD 5] ∨ u ≡ 3 [ZMOD 5] ∨ u ≡ 4 [ZMOD 5]
    by simp only [Int.ModEq];omega) with a|a|a|a <;> exact (a.pow 4).trans (by decide)

private theorem sign_cancel {M : ℕ} {R t T C : ℤ}
    (m : M%8=1) (odd : t%2=1) (d : t ∣ T)
    (support : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ T)
    (eq : (M:ℤ)=5+2*t*R^4+T*C) (ft : 5∣t) (fc : 5∣C) : False := by
  obtain ⟨u,rfl⟩ := ft
  obtain ⟨c,rfl⟩ := fc
  have five : 5 ∣ M := by
    have e : (5:ℤ) ∣ M := ⟨1+2*u*R^4+T*c,by linarith only [eq]⟩
    exact_mod_cast e
  obtain ⟨N,hN⟩ := five
  rw [hN] at eq
  push_cast at eq
  have e : (N:ℤ)=1+2*u*R^4+T*c := by linarith only [eq]
  apply sign_unit (R:=R) (t:=u) (by omega : N%8=5) (by omega)
  · have a : u∣T := (dvd_mul_left u 5).trans d
    rw [e,add_assoc,add_sub_cancel_left]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left a _)
  intro p hp
  have h : p∈M.primeFactors := Nat.primeFactors_mono (by rw [hN];exact dvd_mul_left _ _)
    (by omega : M≠0) hp
  have pn : (p:ℤ)∣N := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  rw [e] at pn
  exact (dvd_add_left (dvd_mul_of_dvd_left (support p h) c)).mp pn

theorem forced_five {X R S t : ℤ} {M : ℕ}
    (ex : X=R*S) (hp : X^2-1 ≠ 0) (low : 4∣X) (odd : t%2=1) (d : t∣X^2-1)
    (eq : R^4-S^4=t*(X^2-1)) (me : (M:ℤ)*(X^2-1)=R^16*X^2-1)
    (support : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ X^2-1) : 5∣X := by
  by_contra h
  have fr := unit_fourth (u:=R) (fun q => h (by rw [ex]; exact dvd_mul_of_dvd_left q _))
  have fs := unit_fourth (u:=S) (fun q => h (by rw [ex]; exact dvd_mul_of_dvd_right q _))
  have m : M%8=1 := by
    have b : (8:ℤ)∣(M:ℤ)-1 := by
      have l : (8:ℤ)∣X^2 := (by decide : (8:ℤ)∣4^2).trans (pow_dvd_pow_of_dvd low _)
      rw [show (M:ℤ)-1=X^2*((M:ℤ)-R^16) by linarith only [me]]
      exact dvd_mul_of_dvd_left l _
    omega
  let H := t*R^4+X^2+1
  let C := H*(R^8+1+H)+2
  have e : R^8-1=H*(X^2-1) := by
    unfold H
    linear_combination R^4*eq - (X^3+X^2*(R*S)+X*(R*S)^2+(R*S)^3)*ex
  have z : (M:ℤ)=R^16+(R^8+1)*H := by
    apply mul_right_cancel₀ hp
    linear_combination me+(R^8+1)*e
  have f : (M:ℤ)=5+2*t*R^4+(X^2-1)*C := by
    rw [z]
    unfold C H at *
    linear_combination (R^8+1+(t*R^4+X^2+1))*e
  have ft : 5 ∣ t := by
    by_contra u
    have b : 5∣t*(X^2-1) := by rw [←eq];exact Int.modEq_iff_dvd.mp (fs.trans fr.symm)
    have p : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
    have a := (p.dvd_mul.mp b).resolve_left u
    apply u
    apply sign_five (t:=t) (R:=R) m odd
    · rw [f,add_assoc,add_sub_cancel_left]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left d _)
    · intro q hq
      have qm : (q:ℤ)∣M := by exact_mod_cast Nat.dvd_of_mem_primeFactors hq
      rw [f] at qm
      exact (dvd_add_left (dvd_mul_of_dvd_left (support q hq) C)).mp qm
    rw [f]
    have w := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left a C)
    simpa using ((Int.modEq_zero_iff_dvd.mpr (dvd_refl (5:ℤ))).add
      (fr.mul_left (2*t))).add w
  apply sign_cancel m odd d support f ft
  have hx : X^2 ≡ 1 [ZMOD 5] := Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr (ft.trans d))
  have hH : H ≡ 2 [ZMOD 5] := by
    simpa [H] using (((Int.modEq_zero_iff_dvd.mpr ft).mul_right (R^4)).add hx).add_right 1
  have h8 : R^8 ≡ 1 [ZMOD 5] := by simpa [←pow_mul] using fr.pow 2
  exact Int.modEq_zero_iff_dvd.mp
    (((hH.mul ((h8.add_right 1).add hH)).add_right 2).trans (by decide))

#print axioms forced_five
end ErdosWoods.Three.Benelux.Regular
