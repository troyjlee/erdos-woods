import Three.BeneluxDivisorTriple

/-! # An odd endpoint cannot be a lone 3 or 11 power -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem odd_sq {p n m : ℕ} (q : ℕ) (h : p^n ≡ 1 [MOD m])
    (half : (p^q)^2 ≡ 1 [MOD m]) (ne : ¬p^q ≡ 1 [MOD m]) :
    ∃ u : ℕ, p^n=u^2 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨p^k, by rw [hk,pow_add,pow_two]⟩
  exfalso
  have f := h.pow q
  rw [one_pow,Nat.pow_right_comm,hk,pow_succ,pow_mul] at f
  have g := (half.pow k).mul_right (p^q)
  rw [one_pow,one_mul] at g
  exact ne (g.symm.trans f)

private theorem base {p U W : ℕ} (up : 1<U) (wp : 1<W) (cp : U.Coprime W)
    (mod4 : W%4=1) (alts : p=3 ∨ p=7 ∨ p=11)
    (support : ∀ q : ℕ, q.Prime → q ∣ U*W → q=2 ∨ q=p)
    (cross : p ∣ W → p ∣ 2*U-2) :
    (∃ w : ℕ, W=w^2) ∧ (p=7 ∨ ∃ u : ℕ, U=u^2) := by
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd (show W≠1 by omega)
  have pd : p ∣ W := by
    rcases support q hq (dvd_mul_of_dvd_right h U) with b|b
    · rw [b] at h;omega
    rwa [←b]
  have w : W=p^W.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro r pr dr
    exact (support r pr (dvd_mul_of_dvd_right dr U)).resolve_left
      (by intro e;rw [e] at dr;omega)
  have u : U=2^U.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro r pr dr
    apply (support r pr (dvd_mul_of_dvd_left dr W)).resolve_right
    rintro rfl
    exact pr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd dr pd)
  have h4 : W ≡ 1 [MOD 4] := mod4
  have h2 : U ≡ 1 [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (c:=2) (by rcases alts with rfl|rfl|rfl <;> decide)
    rw [mul_one]
    obtain ⟨i,hi⟩ := cross pd
    rw [show 2*U=2+p*i by omega]
    simp [Nat.ModEq]
  constructor
  · rw [w] at h4 ⊢
    exact odd_sq 1 h4 (by rcases alts with rfl|rfl|rfl <;> decide)
      (by rcases alts with rfl|rfl|rfl <;> decide)
  rw [u] at h2 ⊢
  rcases alts with rfl|rfl|rfl
  · exact .inr (odd_sq 1 h2 (by decide) (by decide))
  · exact .inl rfl
  exact .inr (odd_sq 5 h2 (by decide) (by decide))

theorem small_support {x y s U W : ℕ} (hx : 1<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (m : x+1 ∣ y+1) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1)
    {p : ℕ} (alts : p=3 ∨ p=7 ∨ p=11)
    (support : ∀ q : ℕ, q.Prime → q ∣ U*W → q=2 ∨ q=p) :
    p=7 ∧ ((∃ u : ℕ, U=u^2) ∨ (∃ w : ℕ, W=w^2)) := by
  obtain ⟨up,wp,cp,_⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r gap
  have e1 : 2*U=2+(x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    linarith only [gap,l,Nat.sub_add_cancel lt.le]
  have e2 : 2*W=2+(x+1)*x*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [gap,r,Nat.sub_add_cancel lt.le]
  have pr : p.Prime := by rcases alts with rfl|rfl|rfl <;> decide
  have dt := sixteen_endpoints (by omega) lt same m gap par
  have split : 8∣x ∨ 8∣x+2 := by
    have h : x*(x+2)%16=0 := Nat.dvd_iff_mod_eq_zero.mp dt
    rw [Nat.mul_mod] at h
    generalize ea : x%16=a at h
    generalize eb : (x+2)%16=b at h
    have g : a<16 := by omega
    interval_cases a <;> omega
  have ns : ¬ ((∃ u : ℕ, U=u^2) ∧ (∃ w : ℕ, W=w^2)) := by
    rintro ⟨⟨u,hu⟩,w,hw⟩
    exact endpoint_no_squares hx lt same ⟨u,w,by rw [l,hu],by rw [r,hw]⟩
  rcases split with dx|dx
  · have g : 8∣(x+1)*x*s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx _) _
    have j : p ∣ W → p ∣ 2*U-2 := by
      intro d
      have q := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
        (pr.mem_primeFactors (show p∣y+2 by rw [r];exact dvd_mul_of_dvd_right d _) (by omega)))
      rw [e1,Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right q _) _
    obtain ⟨w,q⟩ := base up wp cp (by omega) alts support j
    exact ⟨q.resolve_right (fun u => ns ⟨u,w⟩),.inr w⟩
  have g : 8∣(x+1)*(x+2)*s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx _) _
  have j : p ∣ U → p ∣ 2*W-2 := by
    intro d
    have q : p∣x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (pr.mem_primeFactors (show p∣y+0 by rw [l,add_zero];exact dvd_mul_of_dvd_right d _) (by omega)))
    rw [e2,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right q _) _
  rw [mul_comm U] at support
  obtain ⟨u,q⟩ := base wp up cp.symm (by omega) alts support j
  exact ⟨q.resolve_right (fun w => ns ⟨u,w⟩),.inl u⟩

end ErdosWoods.Three.Benelux.Dividing.Nine
