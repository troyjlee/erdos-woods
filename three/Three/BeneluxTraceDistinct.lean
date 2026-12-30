import Three.BeneluxTraceCompanion

/-!
# Distinct prime divisors in the odd-index case

A prime index contributes its own prime exactly once to U(m).
At composite indices, composition supplies two coprime factors in
the difference. In both cases U(m) has at least four prime divisors.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem linear_term (z : ℤ) (m : ℕ) :
    6*U z m ≡ 6*m + m*((m:ℤ)^2-1)*z [ZMOD z^2] := by
  induction m using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k ih j =>
    rw [U.eq_3]
    have e := (j.mul_left (z+2)).sub ih
    rw [show 6*((z+2)*U z (k+1)-U z k)=(z+2)*(6*U z (k+1))-6*U z k by ring]
    apply e.trans
    rw [Int.modEq_iff_dvd]
    refine ⟨-((k:ℤ)+1)*(((k:ℤ)+1)^2-1),?_⟩
    push_cast;ring

theorem U.not_double {p : ℕ} {z : ℤ} (hp : p.Prime) (big : 5≤p)
    (dv : (p:ℤ)∣z) : ¬(p:ℤ)^2∣U z p := by
  intro bad
  have e := (linear_term z p).of_dvd (pow_dvd_pow_of_dvd dv 2)
  have g : (p:ℤ)^2 ∣ 6*(p:ℤ) := by
    have h := e.dvd_iff.mp (dvd_mul_of_dvd_right bad 6)
    have f : (p:ℤ)^2∣p*((p:ℤ)^2-1)*z := by
      rw [pow_two]
      exact mul_dvd_mul (dvd_mul_right _ _) dv
    simpa using dvd_sub h f
  rw [pow_two,mul_comm 6] at g
  have p6 : p∣6 := by exact_mod_cast (mul_dvd_mul_iff_left (Nat.prime_iff_prime_int.mp hp).ne_zero).mp g
  have f := hp.dvd_mul.mp (show p∣2*3 from p6)
  rcases f with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

namespace Support

def count (n : ℕ) := n.primeFactors.card

theorem mono {m n : ℕ} (d : m∣n) (p : 0<n) : count m ≤ count n :=
  Finset.card_le_card (Nat.primeFactors_mono d p.ne')

theorem pos {m : ℕ} (h : 1<m) : 1≤count m := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h.ne'
  have := mono d (by omega : 0<m)
  simpa [count,hp.primeFactors] using this

theorem mul {a b : ℕ} (cp : a.Coprime b) (nz : 0<a*b) :
    count (a*b) = count a + count b := by
  unfold count
  rw [Nat.primeFactors_mul (left_ne_zero_of_mul nz.ne') (right_ne_zero_of_mul nz.ne'),
    Finset.card_union_of_disjoint cp.disjoint_primeFactors]

theorem composite {z r k : ℕ} (zp : 0<(z:ℤ)) (kp : 0<k) (rp : 0<r)
    (hit : ∀ p : ℕ, p.Prime → p∣2*k+1 → p∣z) :
    2 ≤ count ((deltaU z r)*(deltaU (traceU z (2*r+1)-2) k)).natAbs := by
  let t := traceU z (2*r+1)-2
  have tp : 0<t := by dsimp [t];have := trace_grows zp (2*r+1) (by omega);omega
  have dif : (deltaU z r).natAbs.Coprime (deltaU t k).natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp l h
    have ll := Int.natCast_dvd.mpr l
    have hh := Int.natCast_dvd.mpr h
    have dvd : (p:ℤ)∣t+4 := by
      rw [show t+4=traceU z (2*r+1)+2 by dsimp [t];omega,deltaU_trace]
      exact dvd_mul_of_dvd_right (dvd_pow ll (by decide : 2≠0)) _
    have pk : (p:ℤ) ∣ ↑(2*k+1:ℕ) := by
      apply ((U.at_minus_four t k).2.of_dvd dvd).dvd_iff.mp
      rw [(U.doubling t k).2,sq_sub_sq]
      exact dvd_mul_of_dvd_right hh _
    have pz := hit p hp (by exact_mod_cast pk)
    have one : (p:ℤ)∣1 := by
      unfold deltaU at ll
      simpa using dvd_sub ll ((by exact_mod_cast pz : (p:ℤ)∣z).trans (U.residue z r))
    exact hp.not_dvd_one (by exact_mod_cast one)
  have l : 1<(deltaU z r).natAbs := U.gap (by omega) rp
  have h : 1<(deltaU t k).natAbs := U.gap (by omega) kp
  rw [Int.natAbs_mul,mul dif (Nat.mul_pos (by omega) (by omega))]
  exact Nat.add_le_add (pos l) (pos h)

end Support

theorem Stride.odd_distinct {z k : ℕ} {b : ℤ} (st : Stride z (2*k+1)) (kp : 2≤k)
    (sq : U z (2*k+1)-U z (2*k)=b^2) :
    4 ≤ (U z (2*k+1)).natAbs.primeFactors.card := by
  obtain ⟨a,c,ab,cb,co,_,_,e⟩ := st.companion (by omega) sq
  let m := 2*k+1
  let d := m.gcd z
  let S := d*(a*c)^2
  have sp : 0<S := by
    have v := U.cast z st.pos k
    have w := U.cast z st.pos (k+1)
    have g := U.growth (z:=z) (by have := st.pos;omega) k
    unfold S d m;omega
  have ac : 0<a*c := by
    have : 0<a := by by_contra! h;rw [show a=0 by omega] at ab;norm_num at ab
    have : 0<c := by by_contra! h;rw [show c=0 by omega] at cb;norm_num at cb
    positivity
  have f : 2 ≤ Support.count ((a*c)^2) := by
    rw [Support.count,Nat.primeFactors_pow _ (by decide : 2≠0)]
    change 2 ≤ Support.count (a*c)
    rw [Support.mul co ac]
    refine Nat.add_le_add (show 1≤Support.count a from ?_) (show 1≤Support.count c from ?_)
    · apply Support.pos;by_contra! h;nlinarith
    · apply Support.pos;by_contra! h;nlinarith
  have pos := st.pos
  have dd : 1<(deltaU z k).natAbs := U.gap (by omega) (by omega)
  have dec : (U z m).natAbs=S*(deltaU z k).natAbs := by
    dsimp only [m]
    rw [(U.doubling z k).2,sq_sub_sq,Int.natAbs_mul,←e,Int.natAbs_natCast]
    rfl
  have cp : S.Coprime (deltaU z k).natAbs := by
    have q := (U.cross z (by have := st.ev;omega) k).symm
    rw [←e,Int.natAbs_natCast] at q
    exact q
  change 4 ≤ Support.count (U z m).natAbs
  rw [dec,Support.mul cp (Nat.mul_pos sp (by omega))]
  by_cases hp : m.Prime
  · have dv := st.support hp (dvd_refl _)
    have de : d=m := Nat.gcd_eq_left dv
    have dis : d.Coprime ((a*c)^2) := by
      rw [de]
      apply hp.coprime_iff_not_dvd.mpr
      intro bad
      apply U.not_double hp (by unfold m;omega) (by exact_mod_cast dv : (m:ℤ)∣z)
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_pow,Int.natAbs_natCast,dec,pow_two]
      apply dvd_mul_of_dvd_left
      unfold S
      rw [de]
      exact mul_dvd_mul_left _ bad
    unfold S at *
    rw [Support.mul dis sp]
    exact Nat.add_le_add (Nat.add_le_add (Support.pos (by rw [de];exact hp.one_lt)) f)
      (Support.pos dd)
  obtain ⟨v,idx⟩ := Nat.minFac_dvd m
  have m1 : 1<m := by unfold m;omega
  have h := Nat.minFac_prime m1.ne'
  have u1 := h.one_lt
  have v1 : 1<v := by
    by_contra! l
    have : v=1 := by by_contra a;rw [show v=0 by omega,mul_zero] at idx;omega
    rw [this,mul_one] at idx
    exact hp (idx.symm ▸ h)
  have odd : Odd (m.minFac*v) := by rw [←idx];unfold m;simp
  obtain ⟨r,hr⟩ := (Nat.odd_mul.mp odd).1
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp odd).2
  rw [hr,hj] at idx
  rw [deltaU_compose pos (show 2*k+1=(2*r+1)*(2*j+1) from idx)]
  refine Nat.add_le_add (f.trans (Support.mono (dvd_mul_left _ _) sp))
    (Support.composite pos (by omega) (by omega) ?_)
  intro p pr dv
  exact st.support pr (dv.trans ⟨_,idx.trans (mul_comm _ _)⟩)

#print axioms Stride.odd_distinct
end ErdosWoods.Three.Benelux.Vieta
