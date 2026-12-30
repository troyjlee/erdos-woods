import Three.BeneluxOddNeighbor
import Three.BeneluxLiftSound

/-!
# Eight divides x and the endpoints each have one odd prime

A prime q congruent to 3 or 5 modulo eight in the center makes 2 a
nonsquare. The right endpoint must therefore have the same squarefree
part on both sides. Distinctness of the classes forces the center to
change. With two specified primes at the center the new center is then
a square, contradicting the prime requirement on the left.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Shared
open scoped NumberTheorySymbols

private theorem classes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (two : ∀ d : ℕ, d.Prime → d ∣ n → d=p ∨ d=q) :
    ∃ t a : ℕ, n=t^2*a ∧ (a=1 ∨ a=p ∨ a=q ∨ a=p*q) := by
  obtain ⟨t,a,e,sf⟩ := exists_sq_mul_squarefree n
  have da : a ∣ p*q := by
    rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff
      (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
    intro d hd
    have pd := Nat.prime_of_mem_primeFactors hd
    have dn : d ∣ n := by rw [←e];exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hd) _
    apply pd.mem_primeFactors _ (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    rcases two d pd dn with rfl|rfl
    · exact dvd_mul_right _ _
    exact dvd_mul_left _ _
  obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp da
  refine ⟨t,b*c,e.symm,?_⟩
  rcases (Nat.dvd_prime hp).mp hb with rfl|rfl <;>
    rcases (Nat.dvd_prime hq).mp hc with rfl|rfl <;> simp

private theorem mod_eight {a t : ℕ} (h : (t^2*a)%8=1) : a%8=1 := by
  have f : ∀ u v : Fin 8, (u.val^2*v.val)%8=1 → v.val=1 := by decide
  apply f ⟨t%8,by omega⟩ ⟨a%8,by omega⟩
  change ((t%8)^2*(a%8))%8=1
  exact ((show t%8 ≡ t [MOD 8] from Nat.mod_mod _ _).pow 2 |>.mul
    (show a%8 ≡ a [MOD 8] from Nat.mod_mod _ _)).trans (show t^2*a ≡ 1 [MOD 8] from h)

private theorem center_class {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pe : p%8≠1) (en : n%8=1)
    (two : ∀ d : ℕ, d.Prime → d ∣ n → d=p ∨ d=q) (ns : ¬IsSquare n) :
    ∃ z : ℕ, n=z^2*(if q%8=1 then q else p*q) := by
  obtain ⟨t,a,e,c⟩ := classes hp hq two
  rw [e] at en
  have h := mod_eight en
  rcases c with rfl|rfl|rfl|rfl
  · exact (ns ⟨t,by simpa [pow_two] using e⟩).elim
  · exact (pe h).elim
  · exact ⟨t,by simpa only [h,↓reduceIte] using e⟩
  have ne : q%8≠1 := by
    intro eq
    rw [Nat.mul_mod,eq,mul_one,Nat.mod_mod] at h
    exact pe h
  exact ⟨t,by simp [ne,e]⟩

private theorem nonresidue {q t : ℕ} (hq : q.Prime) (good : q%8=3 ∨ q%8=5)
    (hit : t^2*2 ≡ 1 [MOD q]) : False := by
  have nd : ¬q ∣ t := by
    intro dv
    exact hq.not_dvd_one ((hit.dvd_iff (dvd_refl q)).mp
      (dvd_mul_of_dvd_left (dvd_pow dv (by decide)) _))
  have f : J(t | q)^2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (hq.coprime_iff_not_dvd.mpr nd).symm.gcd_eq_one
  have h := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hit)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,jacobiSym.one_left,
    jacobiSym.mul_left,jacobiSym.pow_left,f,one_mul,
    jacobiSym.at_two (hq.odd_of_ne_two (by omega)),ZMod.χ₈_nat_eq_if_mod_eight] at h
  split_ifs at h <;> omega

private theorem right_class {n q p : ℕ} (hq : q.Prime) (good : q%8=3 ∨ q%8=5)
    (hp : p.Prime) (ne : p≠2)
    (hit : n ≡ 1 [MOD q]) (en : n%4=2)
    (two : ∀ d : ℕ, d.Prime → d ∣ n → d=2 ∨ d=p) :
    ∃ z : ℕ, n=z^2*(2*p) := by
  obtain ⟨t,a,e,c⟩ := classes Nat.prime_two hp two
  have nt : ¬2∣t := by
    rintro ⟨v,rfl⟩
    have d : 4∣n := ⟨v^2*a,by rw [e];ring⟩
    omega
  have even := Nat.prime_two.dvd_mul.mp (show 2∣t^2*a by rw [←e];omega)
  have ea := even.resolve_left (fun h => nt (Nat.prime_two.dvd_of_dvd_pow h))
  rcases c with rfl|rfl|rfl|rfl
  · omega
  · exact (nonresidue hq good (by rw [←e];exact hit)).elim
  · exact (ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ea).symm).elim
  exact ⟨t,e⟩

/-- When each endpoint has at most one odd prime, two primes at the
center of these residue classes force the smaller center to be square. -/
theorem two_prime_center {x y p q r u : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (s : x+2 ∣ y+2) (eight : 8 ∣ x)
    (left : ∀ d : ℕ, d.Prime → d ∣ x → d=2 ∨ d=p)
    (middle : ∀ d : ℕ, d.Prime → d ∣ x+1 → d=q ∨ d=r)
    (right : ∀ d : ℕ, d.Prime → d ∣ x+2 → d=2 ∨ d=u)
    (hq : q.Prime) (hr : r.Prime) (hu : u.Prime) (ne : u≠2)
    (dq : q ∣ x+1) (good : q%8=3 ∨ q%8=5) :
    IsSquare (x+1) := by
  have large := dividing_start hx lt same l m s
  have high : 4*(x+1)^2 ≤ y := by
    have f := cubic_gap (by omega) lt same l m s
    have e := Nat.sub_add_cancel lt.le
    linarith only [f,e,Nat.mul_le_mul_right ((x+1)*(x+2)) (by omega : 5≤577*x),
      Nat.zero_le x,Nat.zero_le (x^2)]
  have sy : ¬IsSquare (y+1) := by
    intro h
    obtain ⟨a,b,ha,hb,na,nb,diff,ax,bx⟩ :=
      square_center_primes (by omega) (same 0 (by decide)) high h
    exact diff (((left a ha ax).resolve_left na).trans ((left b hb bx).resolve_left nb).symm)
  have yd := eight.trans l
  have cover (i : ℕ) (hi : i < 3) {d : ℕ} (hd : d.Prime) (dv : d ∣ y+i) : d ∣ x+i :=
    Nat.dvd_of_mem_primeFactors ((same i hi).symm.subset (hd.mem_primeFactors dv (by omega)))
  have adj {n : ℕ} (e : q ∣ n+1) : n+2 ≡ 1 [MOD q] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr e).add_right 1
  obtain ⟨b,bx⟩ := right_class hq good hu ne (adj dq) (by omega) right
  obtain ⟨d,dy⟩ := right_class hq good hu ne (adj (dq.trans m)) (by omega)
    (fun v hv dv => right v hv (cover 2 (by decide) hv dv))
  by_contra nx
  obtain ⟨a,ax⟩ := center_class hq hr (by omega) (by omega) middle nx
  obtain ⟨c,cy⟩ := center_class hq hr (by omega) (by omega)
    (fun v hv dv => middle v hv (cover 1 (by decide) hv dv)) sy
  apply Overlap.positions (i:=1) (j:=2) hx lt same (by decide) (by decide)
  refine ⟨a*c*(if r%8=1 then r else q*r)*(b*d*(2*u)),?_⟩
  rw [ax,bx,cy,dy]
  ring

#print axioms two_prime_center
end ErdosWoods.Three.Benelux.Shared
