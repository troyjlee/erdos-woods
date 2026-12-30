import Three.BeneluxWideDivisors
import Three.BeneluxNarrowBound
import Three.BeneluxFifthBarrier

/-!
# The nineteenth power cannot contain a complementary factor

If V divides A¹⁹ then L² = AV gives k = A¹⁰/L integral. The square
comparison now has no factor A on its error term. Instead h = gcd(A²,z)
satisfies k ∣ h⁵, so a large error forces A < 8h.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

private theorem hbound {A z k : ℤ} (ap : 129≤A) (dvd : k∣A^10)
    (eq : z^2=A^10+16*A^9-8*k) :
    |k| ≤ ((Int.gcd (A^2) z : ℕ):ℤ)^5 := by
  have d : k ∣ z^4 := by
    rw [show 4=2*2 by decide, pow_mul,eq]
    obtain ⟨w,hw⟩ := dvd
    refine ⟨w*(A^10+32*A^9+256*A^8)-16*(A^10+16*A^9)+64*k,?_⟩
    linarith only [congrArg (fun v => v*(A^10+32*A^9+256*A^8)) hw]
  have v : k.natAbs ∣ ((A^2).gcd z)^5 := by
    rw [←Int.pow_gcd_pow]
    apply Int.dvd_gcd
    · rw [←pow_mul,Int.natAbs_dvd];exact dvd
    rw [pow_succ,Int.natAbs_dvd]
    exact dvd_mul_of_dvd_left d _
  have nz : (A^2).gcd z ≠ 0 := by
    intro n
    have q := Int.gcd_dvd_left (A^2) z
    rw [n,Nat.cast_zero,zero_dvd_iff] at q
    exact (show 0<A^2 by nlinarith).ne' q
  have r := Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero nz)) v
  have t := Int.ofNat_le.mpr r
  rw [Nat.cast_pow,Int.natCast_natAbs] at t
  exact t

private theorem residue {A u k : ℤ} (res : A%8=1) (dvd : k∣A^10)
    (eq : (mainPart A+2*u)^2=A^10+16*A^9-8*k) :
    u%4=1 ∨ u%4=2 := by
  have r : A^2 ≡ 1 [ZMOD 16] := by
    obtain ⟨a,h⟩ : (8:ℤ) ∣ A-1 := by omega
    rw [Int.modEq_iff_dvd]
    refine ⟨-a*(4*a+1),?_⟩
    rw [show A=1+8*a by omega];ring
  have t : A^10%16=1 := by
    have e := r.pow 5
    rw [←pow_mul,one_pow] at e
    exact e
  have ok : k%2=1 := by
    by_contra h
    have := dvd_trans (by omega : 2∣k) dvd
    omega
  have m : mainPart A%8=1 := by
    have a := (show A ≡ 1 [ZMOD 8] from res).pow 5
    rw [one_pow] at a
    have g : A^5%8=1 := a
    unfold mainPart
    omega
  obtain ⟨c,hc⟩ : (8:ℤ)∣mainPart A-1 := by omega
  obtain ⟨w,hw⟩ : (4:ℤ)∣u-u%4 := by omega
  have p : ((1+2*(u%4))^2)%16=9 := by
    have s : (16:ℤ)∣(mainPart A+2*u)^2-(1+2*(u%4))^2 := by
      refine ⟨(c+w)*(1+2*(u%4)+4*(c+w)),?_⟩
      have e : mainPart A+2*u=1+2*(u%4)+8*(c+w) := by omega
      rw [e];ring
    omega
  by_contra! bad
  rcases (show u%4=0 ∨ u%4=3 by omega) with b|b <;> rw [b] at p <;> contradiction

private theorem dispatch {A u k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lo : 12950≤u) (hi : u≤14500) (dvd : k∣A^10)
    (eq : (mainPart A+2*u)^2=A^10+16*A^9-8*k) : False := by
  have par := residue res dvd eq
  have stop : test u A ≠ true := by
    have d : A^10+16*A^9-(mainPart A+2*u)^2∣8*A^10 := by
      rw [eq,sub_sub_cancel]
      exact mul_dvd_mul_left _ dvd
    unfold test
    rw [Int.emod_eq_zero_of_dvd d]
    decide
  let h : ℤ := (A^2).gcd (mainPart A+2*u)
  have ha : h∣A^2 := Int.gcd_dvd_left _ _
  have hz : h∣mainPart A+2*u := Int.gcd_dvd_right _ _
  have b := hbound ap dvd eq
  by_cases big : A<8*h
  case neg =>
    have p := pow_le_pow_left₀ (show 0≤8*h by unfold h;positivity) (le_of_not_gt big) 5
    apply stop (narrow ap res lo hi (by omega) eq _)
    change |k|≤h^5 at b
    linarith only [b,p]
  have odd : h%2=1 := by
    by_contra he
    have z := dvd_trans (show 2∣h by omega) ha
    rw [sq] at z
    have f : A*A%2=1 := by rw [Int.mul_emod,show A%2=1 by omega];decide
    omega
  have he : h∣2*(1280*A-u) := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (A^3+8*A^2-32*A+256)) hz using 1
    unfold mainPart
    ring
  have d : h∣1280*A-u := by
    obtain ⟨c,e⟩ : (2:ℤ) ∣ h-1 := by omega
    convert dvd_sub (dvd_mul_right h (1280*A-u)) (dvd_mul_of_dvd_left he c) using 1
    linarith only [congrArg (fun v => v*(1280*A-u)) e]
  have du : h∣u^2 := by
    convert dvd_sub (dvd_mul_of_dvd_left ha (1280^2)) (dvd_mul_of_dvd_left d (1280*A+u)) using 1
    ring
  exact stop (wide lo hi par ap res big odd du d)

theorem no_quotient {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤81*A^5) (dvd : k∣A^10) (eq : z^2=A^10+16*A^9-8*k) : False := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,u⟩ := abs_le.mp lim
  have p : A^10%2=1 := by
    have d := (show A ≡ 1 [ZMOD 2] by unfold Int.ModEq;omega).pow 10
    rw [one_pow] at d;exact d
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq];omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  have r : A^5%2=1 := by
    have d := (show A ≡ 1 [ZMOD 2] by unfold Int.ModEq;omega).pow 5
    rw [one_pow] at d;exact d
  obtain ⟨m,hm⟩ : (2:ℤ)∣|z|-mainPart A := by unfold mainPart;omega
  have h : |z|=mainPart A+2*m := by omega
  have lower : 12950≤m := by
    by_contra! bad
    have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤mainPart A+25900 by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,lo,u]
  have upper : m≤14500 := by
    by_contra! bad
    have f := pow_le_pow_left₀ (by omega : 0≤mainPart A+29000)
      (show mainPart A+29000≤|z| by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,hi,l]
  exact dispatch ap res lower upper dvd (by rw [←h,sq_abs,eq])

#print axioms no_quotient
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
