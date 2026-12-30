import Three.BeneluxRegularSign

/-! # Index restrictions on the second regular chain -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Regular
open scoped NumberTheorySymbols

private theorem shift {t a : ℕ} (_e : a+1=t) (k : ℕ) :
    let T := (t:ℤ)^2+2
    ((pair t a (k+2)).1:ℤ) ≡ -((pair t a k).1:ℤ) [ZMOD T] ∧
    ((pair t a (k+2)).2:ℤ) ≡ -((pair t a k).2:ℤ) [ZMOD T] := by
  dsimp only
  rw [pair_step,pair_step t a k]
  simp only [Nat.cast_add,Nat.cast_mul]
  constructor
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((pair t a k).1+(t:ℤ)*((pair t a k).2+(t:ℤ)*(pair t a k).1)),?_⟩
    ring
  rw [Int.modEq_iff_dvd]
  refine ⟨-((pair t a k).2+(t:ℤ)*(pair t a k).1),?_⟩
  ring

private theorem mod_four {t a k R : ℕ} (e : a+1=t) (o : t%2=1)
    (odd : k%2=1) (sq : (pair t a k).1=R^2) : k%4=1 := by
  by_contra u
  have sign (n : ℕ) :
      ((pair t a (4*n+3)).1:ℤ) ≡ -1 [ZMOD ((t:ℤ)^2+2)] := by
    induction n with
    | zero =>
      have a1 : ((pair t a 1).1:ℤ) ≡ 1 [ZMOD ((t:ℤ)^2+2)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨1-(t:ℤ),?_⟩
        simp only [pair,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
        subst t;push_cast;ring
      exact (shift e 1).1.trans a1.neg
    | succ n ih =>
      rw [show 4*n.succ+3=4*n+3+2+2 by omega]
      have h := (shift e (4*n+3+2)).1.trans (shift e (4*n+3)).1.neg
      rw [neg_neg] at h;exact h.trans ih
  have n : (t^2+2)%4=3 := by
    rw [Nat.add_mod,Nat.pow_mod]
    rcases (show t%4=1 ∨ t%4=3 by omega) with h|h <;> rw [h]
  have w := sign (k/4)
  rw [show 4*(k/4)+3=k by omega,sq,Nat.cast_pow] at w
  have l := jacobiSym.mod_left' (b:=t^2+2) (a₁:=(R:ℤ)^2) (a₂:=-1) (by push_cast;exact w)
  rw [jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega),ite_eq_right (by omega)] at l
  nlinarith only [l,sq_nonneg J((R:ℤ) | t^2+2)]

theorem second_seed {R S t : ℕ} (odd : t%2=1)
    (rp : 1<R) (sp : 1<S) (cop : R.Coprime S) (ox : (R*S)%2=1)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    t%8=1 ∧ (t:ℤ) ∣ ((R*S:ℕ):ℤ)^2+1 ∧
    ∃ a k : ℕ, a+1=t ∧ pair t a k=(R^2,S^2) ∧ k%12=1 ∧ 13≤k := by
  obtain ⟨a,k,p,alt⟩ := parity odd rp sp cop eq
  obtain ⟨h,hk,_,e⟩ := alt.resolve_left (by
    intro h
    have := dvd_mul_of_dvd_right h.2.2.1 R
    omega) |>.resolve_left (by
      intro h
      have := dvd_mul_of_dvd_left h.2.2.1 S
      omega)
  have q := mod_four (k:=k) (R:=R) e odd (by omega) (by rw [p])
  have step (n : ℕ) : (pair t a n).1 ≡ a [MOD t] ∧ (pair t a n).2 ≡ 1 [MOD t] := by
    induction n with
    | zero => exact ⟨.refl _,.refl _⟩
    | succ n ih =>
      rw [pair_step]
      exact ⟨(Nat.ModEq.add (.refl _) (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_right _ _))).trans ih.1,(Nat.ModEq.add (.refl _)
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))).trans ih.2⟩
  have prod := (step k).1.mul (step k).2
  rw [p] at prod
  have d : t ∣ (R*S)^2+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.trans _ (Nat.modEq_zero_iff_dvd.mpr (dvd_refl t))
    rw [mul_pow];simpa [e] using prod.add_right 1
  have nk : k≠1 := by
    rintro rfl
    simp only [pair,Prod.mk.injEq] at p
    rw [←e] at p
    rcases le_or_gt S a with z|z
    · nlinarith only [p.2,Nat.pow_le_pow_left z 2]
    nlinarith only [p.2,Nat.pow_le_pow_left (show a+1≤S by omega) 2,show 0<a by
      by_contra! h;rw [show a=0 by omega] at p;nlinarith only [p.2,sp]]
  exact ⟨h,by exact_mod_cast d,a,k,e,p,by omega,by omega⟩

#print axioms second_seed
end ErdosWoods.Three.Benelux.Regular
