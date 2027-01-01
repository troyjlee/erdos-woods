import Match.SharedCompare

/-! # Identifying two larger partners from shared tenfold primes -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
namespace ErdosWoods.Three
open Benelux
variable {x y z : ℕ}

theorem match_shared_unique {H D : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (hp : 3≤H)
    (py : H∣highPart (x+1) (y+1)) (pz : H∣highPart (x+1) (z+1))
    (ey : D∣tenExcess (x+1) (y+1)) (ez : D∣tenExcess (x+1) (z+1)) :
    let X := x+1
    let F := tenExcess X (y+1)/D
    let T := highPart X (y+1)/H
    (2^100*F≤H^10 ∨ 2^5338*F^54≤X ∨ 2^1320*F^15*T^4≤X) → y=z := by
  intro X F T wide
  let d := H^9*D
  obtain ⟨V,v⟩ := div 1 (by decide)
  obtain ⟨W,w⟩ := div' 1 (by decide)
  have dv : d∣V := (Nat.mul_dvd_mul (dvd_refl _) ey).trans (Excess.paid v py)
  have dw : d∣W := (Nat.mul_dvd_mul (dvd_refl _) ez).trans (Excess.paid w pz)
  have p : highPart (x+1) (y+1)=H*T := (Nat.mul_div_cancel' py).symm
  have e : tenExcess (x+1) (y+1)=F*D := (Nat.div_mul_cancel ey).symm
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨t,lo',gap',_⟩ := high_data lt' same' div'
  have a : s<d := SharedExcess.small lt same div lt same div gap hp py p e wide
  have b : t<d := SharedExcess.small lt same div lt' same' div' gap' hp pz p e wide
  have g := Excess.form lt v (by omega) gap
  have h := Excess.form lt' w (by omega) gap'
  have eq : s+V*t=t+W*s := by
    have f : 2*V+s=2+s*(x+1)^2 := by omega
    have k : 2*W+t=2+t*(x+1)^2 := by omega
    linarith only [congrArg (· * t) f, congrArg (· * s) k]
  have av : V*t ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv t)
  have aw : W*s ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dw s)
  have mo : s ≡ t [MOD d] := by
    have u := av.add_left s
    rw [eq] at u
    simpa using u.symm.trans (aw.add_left t)
  rw [←mo.eq_of_lt_of_lt a b,←gap] at gap'
  omega

theorem match_concentrated_unique {p : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (pr : p.Prime) (dx : p∣x+1)
    (sel : 10*(x+1).factorization p≤(y+1).factorization p)
    (sel' : 10*(x+1).factorization p≤(z+1).factorization p) :
    let X := x+1
    let H := p^(X.factorization p)
    let test := fun w : ℕ =>
      let E := tenExcess X (w+1)
      let F := E/p^(E.factorization p)
      let T := highPart X (w+1)/H
      2^100*F≤H^10 ∨ 2^5338*F^54≤X ∨ 2^1320*F^15*T^4≤X
    test y → test z → y=z := by
  intro X H test a b
  have xp : 0<x+1 := by omega
  have u := pr.factorization_pos_of_dvd xp.ne' dx
  have hp : 3≤H := by
    rcases eq_or_lt_of_le pr.two_le with two|three
    · have d : 2∣highPart (x+1) (y+1) := by
        rw [two]
        exact (dvd_pow_self p u.ne').trans (highPart_full pr sel)
      have eight := ((match_high_split lt same div).2.1 d).trans (highPart_dvd _ _)
      have ex := (pr.pow_dvd_iff_le_factorization xp.ne').mp
        (show p^3∣x+1 by rw [←two];exact eight)
      exact (by rw [←two];decide : 3≤p^3).trans (Nat.pow_le_pow_right pr.pos ex)
    exact (show 3≤p from three).trans (Nat.le_self_pow u.ne' _)
  have py : H∣highPart (x+1) (y+1) := highPart_full pr sel
  have pz : H∣highPart (x+1) (z+1) := highPart_full pr sel'
  let E := tenExcess X (y+1)
  let E' := tenExcess X (z+1)
  have ey : p^(E.factorization p)∣E :=
    (pr.pow_dvd_iff_le_factorization (tenExcess_pos (by omega)).ne').mpr le_rfl
  have ez : p^(E'.factorization p)∣E' :=
    (pr.pow_dvd_iff_le_factorization (tenExcess_pos (by omega)).ne').mpr le_rfl
  rcases le_total (E.factorization p) (E'.factorization p) with l|l
  · exact match_shared_unique lt same div lt' same' div' hp py pz ey
      ((Nat.pow_dvd_pow p l).trans ez) a
  exact (match_shared_unique lt' same' div' lt same div hp pz py ez
    ((Nat.pow_dvd_pow p l).trans ey) b).symm

#print axioms match_shared_unique
#print axioms match_concentrated_unique
end ErdosWoods.Three
