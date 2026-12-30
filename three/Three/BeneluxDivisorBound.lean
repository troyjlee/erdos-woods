import Three.BeneluxDivisorSmall

/-! # The odd auxiliary parameter is at least 129 -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem from_square {z : ℤ} {V : ℕ} (eq : z^2=81*V) :
    ∃ w : ℕ, V=w^2 := by
  have q := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at q
  change z.natAbs^2=9^2*V at q
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show 9^2 ∣ z.natAbs^2 from ⟨V,q⟩)
  rw [hw,mul_pow] at q
  exact ⟨w,Nat.eq_of_mul_eq_mul_left (by decide : 0<9^2) q.symm⟩

private theorem power_support {q p k n : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q∣2^k*p^n) : q=2 ∨ q=p := by
  rcases hq.dvd_mul.mp h with a|a
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow a))
  exact .inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow a))

theorem odd_lower {x y s V : ℕ} {A : ℤ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (mid : y+1=(x+1)*V) (right : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1)
    (eq : (2*((x:ℤ)+1)^2+2-s)^2=A*V) : 129≤A := by
  have hi := dividing_start hx lt same left ⟨V,mid⟩ right
  have nz : A≠25 := by rintro rfl;exact no_twenty_five hx lt same left mid right gap eq
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  let g := (U*W).gcd (x*(x+2))
  obtain ⟨am,da,_,_,f⟩ := divisor_data hx lt same l mid r gap par eq
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ (by omega : 0<y+1))
  have ap : 0≤A := nonneg_of_mul_nonneg_left (eq ▸ sq_nonneg _) (by positivity : (0:ℤ)<V)
  have cover (q : ℕ) (pr : q.Prime) (h : q∣U*W) : q∣g := by
    apply Nat.dvd_gcd h
    rcases pr.dvd_mul.mp h with u|w
    · have v := pr.mem_primeFactors (show q∣y+0 by rw [l,add_zero];exact dvd_mul_of_dvd_right u _)
        (by omega)
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset v)) _
    have v := pr.mem_primeFactors (show q∣y+2 by rw [r];exact dvd_mul_of_dvd_right w _)
      (by omega)
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset v)) _
  have bound (q : ℕ) (pr : q.Prime) (h : q∣U*W) : q∣(A-25).natAbs :=
    (cover q pr h).trans (Int.natCast_dvd.mp da)
  by_contra! sm
  by_cases j : A=81
  · subst A
    have support (q : ℕ) (pr : q.Prime) (h : q∣U*W) : q=2 ∨ q=7 :=
      power_support (k:=3) (n:=1) pr (by decide) (bound q pr h)
    obtain ⟨_,t⟩ := small_support (by omega) lt same l ⟨V,mid⟩ r gap par (.inr (.inl rfl)) support
    obtain ⟨w,hw⟩ := from_square eq
    rcases t with ⟨u,hu⟩|⟨u,hu⟩
    · have ne := Overlap.positions hx lt same (i:=0) (j:=1) (by decide) (by decide)
      change ¬IsSquare (x*y*((x+1)*(y+1))) at ne
      rw [mid,l,hu,hw] at ne
      exact ne ⟨x*u*(x+1)*w,by ring⟩
    have ne := Overlap.positions hx lt same (i:=1) (j:=2) (by decide) (by decide)
    rw [mid,r,hu,hw] at ne
    exact ne ⟨(x+1)*w*(x+2)*u,by ring⟩
  by_cases k : A=113
  · subst A
    have support (q : ℕ) (pr : q.Prime) (h : q∣U*W) : q=2 ∨ q=11 :=
      power_support (k:=3) (n:=1) pr (by decide) (bound q pr h)
    have := (small_support (by omega) lt same l ⟨V,mid⟩ r gap par (.inr (.inr rfl)) support).1
    omega
  have support (q : ℕ) (pr : q.Prime) (h : q∣U*W) : q=2 ∨ q=3 := by
    have dv := bound q pr h
    by_cases exc : A=65 ∨ A=105
    · have m : q ∣ 2^4*5^1 := dv.trans (by rcases exc with rfl|rfl <;> decide)
      rcases power_support pr (by decide) m with ok|rfl
      · exact .inl ok
      have g5 : (5:ℤ)∣g := by exact_mod_cast cover 5 pr h
      have z : (25:ℤ)∣A-25 := (mul_dvd_mul (dvd_refl 5) g5).trans (f g5)
      omega
    have d : (A-25).natAbs∣(2^6*3^2:ℕ) := by
      rcases (show A=1 ∨ A=9 ∨ A=17 ∨ A=33 ∨ A=41 ∨ A=49 ∨ A=57 ∨
          A=73 ∨ A=89 ∨ A=97 ∨ A=121 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact power_support pr Nat.prime_three (dv.trans d)
  have := (small_support (by omega) lt same l ⟨V,mid⟩ r gap par (.inl rfl) support).1
  omega

#print axioms odd_lower
end ErdosWoods.Three.Benelux.Dividing.Nine
