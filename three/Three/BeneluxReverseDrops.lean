import Three.Benelux
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Divisibilities needed for a cubic at an endpoint. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

theorem drop {X Y A : ℕ} (hx : 0 < X) (back : X ∣ Y^2) (cube : X^3=Y*A) :
    let u := X/X.gcd Y
    0 < u ∧ X = X.gcd Y*u ∧ u^2 ∣ X ∧ u^5 ∣ A ∧ A ∣ u*(A.gcd X)^2 := by
  intro u
  let g := X.gcd Y
  let v := Y/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left Y hx
  have x : X = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)).symm
  have y : Y = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)).symm
  have pos : 0 < u := Nat.pos_of_mul_pos_left (x ▸ hx : 0 < g*u)
  have dvd : u ∣ g := by
    apply Nat.dvd_of_mul_dvd_mul_left pg
    rw [←x,←sq]
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) back
  have div : u^2 ∣ X := by
    rw [x,sq]
    exact mul_dvd_mul dvd (dvd_refl _)
  have eq : u*X^2 = v*A := by
    apply Nat.eq_of_mul_eq_mul_left pg
    rw [←mul_assoc,←mul_assoc,←x,←y,←pow_succ']
    exact cube
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd pg
  have div5 : u^5 ∣ A := by
    apply (cop.pow_left 5).dvd_of_dvd_mul_left
    rw [←eq,show 5=1+2*2 from rfl,pow_add,pow_one,pow_mul]
    exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd div 2)
  refine ⟨pos,x,div,div5,?_⟩
  rw [←Nat.pow_gcd_pow,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) (eq.symm ▸ dvd_mul_left _ _)

theorem extract {X A N M : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (M:ℤ)*N = 4*((A:ℤ)+3*s*X+2)^2) :
    (4*(A.gcd X:ℤ)) ∣ ((M:ℤ)-8)*N ∧ (A.gcd X:ℤ) ∣ 2*((M:ℤ)-8) := by
  let d := A.gcd X
  obtain ⟨a,ha⟩ := show d ∣ A from Nat.gcd_dvd_left _ _
  obtain ⟨x,hx⟩ := show d ∣ X from Nat.gcd_dvd_right _ _
  zify at ha hx
  have one : (4*(d:ℤ)) ∣ ((M:ℤ)-8)*N := by
    refine ⟨(a:ℤ)*(A+6*s*X+4)+x*(7*(X:ℤ)+6*s),?_⟩
    rcases hs with rfl|rfl
    · linear_combination hm - 8*hn + 4*((A:ℤ)+6*X+4)*ha + 4*(7*(X:ℤ)+6)*hx
    · linear_combination hm - 8*hn + 4*((A:ℤ)-6*X+4)*ha + 4*(7*(X:ℤ)-6)*hx
  refine ⟨one,?_⟩
  obtain ⟨k,hk⟩ := one
  refine ⟨4*k-((M:ℤ)-8)*x*(X+3*s),?_⟩
  rcases hs with rfl|rfl
  · linear_combination hk - ((M:ℤ)-8)*hn - ((M:ℤ)-8)*(X+3:ℤ)*hx
  · linear_combination hk - ((M:ℤ)-8)*hn - ((M:ℤ)-8)*(X-3:ℤ)*hx

theorem reduced {X A u D N : ℕ} {s : ℤ}
    (hn : (N:ℤ) = (X+s)*(X+2*s)) (hs : s = 1 ∨ s = -1)
    (dx : u^2 ∣ X) (da : u^5 ∣ A)
    (full : 4*A.gcd X ∣ D*N) (part : A.gcd X ∣ 2*D) :
    u^2 ∣ D ∧ (2 ∣ u → 2*u^2 ∣ D) := by
  have dg := Nat.dvd_gcd ((pow_dvd_pow u (by decide : 2 ≤ 5)).trans da) dx
  have d := dg.trans part
  by_cases ev : 2 ∣ u
  · have x4 : 4 ∣ X := (pow_dvd_pow_of_dvd ev 2).trans dx
    obtain ⟨k,hk⟩ := x4
    zify at hk
    have n2 : N%4=2 := by
      have : (4:ℤ) ∣ (N:ℤ)-2 := by
        refine ⟨(k:ℤ)*(X+3*s),?_⟩
        rcases hs with rfl|rfl
        · linear_combination hn + ((X:ℤ)+3)*hk
        · linear_combination hn + ((X:ℤ)-3)*hk
      omega
    have h : 4*u^2 ∣ D*N := (Nat.mul_dvd_mul_left 4 dg).trans full
    have h4 : u^2 ∣ N-2 := by
      rw [←Int.ofNat_dvd,Nat.cast_sub (by omega : 2 ≤ N)]
      obtain ⟨l,hl⟩ := dx
      zify at hl
      push_cast
      refine ⟨(l:ℤ)*(X+3*s),?_⟩
      rcases hs with rfl|rfl
      · linear_combination hn + ((X:ℤ)+3)*hl
      · linear_combination hn + ((X:ℤ)-3)*hl
    have even : 2 ∣ D := by
      have : 4 ∣ 2*D := (pow_dvd_pow_of_dvd ev 2).trans d
      omega
    have div : u^2 ∣ D := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      have h' : 2*u^2 ∣ D*N := (Nat.mul_dvd_mul_right (by decide) _).trans h
      have adj : 2*u^2 ∣ D*(N-2) :=
        mul_dvd_mul even h4
      rw [show 2*D=D*N-D*(N-2) by rw [Nat.mul_sub, Nat.sub_sub_self
        (Nat.mul_le_mul_left D (by omega : 2 ≤ N)),mul_comm]]
      exact Nat.dvd_sub h' adj
    have d4 := (pow_dvd_pow_of_dvd ev 2).trans div
    refine ⟨div,fun _ => Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_⟩
    rw [←mul_assoc,show 2*2 = 4 from rfl, show 2*D=D*N-D*(N-2) by
      rw [Nat.mul_sub,Nat.sub_sub_self (Nat.mul_le_mul_left D (by omega : 2 ≤ N)),mul_comm]]
    exact Nat.dvd_sub h (mul_dvd_mul d4 h4)
  · exact ⟨((Nat.prime_two.coprime_iff_not_dvd.mpr ev).symm.pow_left 2).dvd_of_dvd_mul_left d,
      fun h => (ev h).elim⟩

#print axioms drop
#print axioms reduced
end ErdosWoods.Three.Benelux.Reverse.Edge
