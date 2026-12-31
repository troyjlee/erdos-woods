import Three.BeneluxHighQuotient
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Spacing from concentration of the excess at one prime

For a fixed multiplier, eliminating it between two center equations transfers
a common divisor of the quotients to the difference of the center squares.
If a is the smaller valuation of the centers, at most a+1 powers of p can
divide both their sum and their difference. This leaves at least seven
powers beyond the common part of the excess, including at p = 2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

variable {p s X₁ X₂ X₃ Y₁ Y₂ Y₃ V₁ V₂ V₃ k M : ℕ}

private theorem excess_lift {X Y V a : ℕ} (pr : p.Prime) (xp : 0<X) (yp : 0<Y)
    (v : Y=X*V) (ak : a ≤ X.factorization p) (kp : 0<k)
    (ek : k ≤ (tenExcess X Y).factorization p) : p^(k+9*a) ∣ V := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  rw [tenExcess_factorization xp yp,v,Nat.factorization_mul xp.ne' vp.ne',
    Finsupp.add_apply] at ek
  exact (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)

private theorem square_transfer {T : ℕ} (hp : 2≤s)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2)
    (d₁ : T∣V₁) (d₂ : T∣V₂) : X₁^2 ≡ X₂^2 [MOD T] := by
  have h : X₁^2 + (V₁*X₂^2+V₂) = X₂^2 + (V₂*X₁^2+V₁) := by
    have h₁ : 2*V₁+s = s*X₁^2+2 := by omega
    have h₂ : 2*V₂+s = s*X₂^2+2 := by omega
    linarith only [h₁,h₂,congrArg (· * X₂^2) h₁,congrArg (· * X₁^2) h₂]
  have a := (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left d₁ (X₂^2)) d₂)).add_left (X₁^2)
  have b := (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left d₂ (X₁^2)) d₁)).add_left (X₂^2)
  rw [h,add_zero] at a
  rw [add_zero] at b
  exact a.symm.trans b

private theorem square_split {A B a : ℕ} (pr : p.Prime) (ap : 0<A) (lt : A<B)
    (pa : 0<a) (eq : a=min (A.factorization p) (B.factorization p))
    (c : A^2 ≡ B^2 [MOD p^(k+9*a)]) :
    A ≡ B [MOD p^(k+7)] ∨ p^(k+7) ∣ A+B := by
  have bp := ap.trans lt
  have dp := Nat.sub_pos_of_lt lt
  have sp : 0<A+B := by omega
  have prod : p^(k+9*a) ∣ (B-A)*(A+B) := by
    rw [show (B-A)*(A+B)=B^2-A^2 by
      apply Nat.eq_sub_of_add_eq
      nlinarith only [congrArg (· * (A+B)) (Nat.sub_add_cancel lt.le)]]
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left lt.le _)).mp c
  rw [pr.pow_dvd_iff_le_factorization (Nat.mul_pos dp sp).ne',
    Nat.factorization_mul dp.ne' sp.ne',Finsupp.add_apply] at prod
  rw [Nat.modEq_iff_dvd' lt.le,pr.pow_dvd_iff_le_factorization dp.ne',
    pr.pow_dvd_iff_le_factorization sp.ne']
  by_contra! both
  have hd : p^(a+2) ∣ B-A := (pr.pow_dvd_iff_le_factorization dp.ne').mpr (by omega)
  have hs : p^(a+2) ∣ A+B := (pr.pow_dvd_iff_le_factorization sp.ne').mpr (by omega)
  have da := Nat.dvd_sub hs hd
  have db := dvd_add hs hd
  rw [show A+B-(B-A)=2*A by omega,
    pr.pow_dvd_iff_le_factorization (Nat.mul_pos (by decide) ap).ne',
    Nat.factorization_mul (by decide) ap.ne',Finsupp.add_apply] at da
  rw [show A+B+(B-A)=2*B by omega,
    pr.pow_dvd_iff_le_factorization (Nat.mul_pos (by decide) bp).ne',
    Nat.factorization_mul (by decide) bp.ne',Finsupp.add_apply] at db
  have t : Nat.factorization 2 p ≤ 1 := by
    by_cases d : p∣2
    · rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d,Nat.prime_two.factorization_self]
    rw [Nat.factorization_eq_zero_of_not_dvd d]
    decide
  omega

/-- Two centers with at least k common powers in the excess are equal or
opposite modulo p^(k+7). -/
theorem excess_spacing_pow (pr : p.Prime) (hp : 2≤s)
    (x₁ : 0<X₁) (x₂ : 0<X₂) (y₁ : 0<Y₁) (y₂ : 0<Y₂)
    (v₁ : Y₁=X₁*V₁) (v₂ : Y₂=X₂*V₂) (d₁ : p∣X₁) (d₂ : p∣X₂)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2)
    (kp : 0<k) (e₁ : k ≤ (tenExcess X₁ Y₁).factorization p)
    (e₂ : k ≤ (tenExcess X₂ Y₂).factorization p) :
    X₁ ≡ X₂ [MOD p^(k+7)] ∨ p^(k+7)∣X₁+X₂ := by
  let a := min (X₁.factorization p) (X₂.factorization p)
  have ap : 0<a := lt_min (pr.factorization_pos_of_dvd x₁.ne' d₁)
    (pr.factorization_pos_of_dvd x₂.ne' d₂)
  have c := square_transfer hp g₁ g₂
    (excess_lift pr x₁ y₁ v₁ (show a≤_ from min_le_left _ _) kp e₁)
    (excess_lift pr x₂ y₂ v₂ (show a≤_ from min_le_right _ _) kp e₂)
  rcases lt_trichotomy X₁ X₂ with lt|eq|lt
  · exact square_split pr x₁ lt ap rfl c
  · exact .inl (eq ▸ Nat.ModEq.refl _)
  rcases square_split pr x₂ lt ap (min_comm _ _) c.symm with h|h
  · exact .inl h.symm
  exact .inr (add_comm X₂ X₁ ▸ h)

theorem excess_spacing_min (pr : p.Prime) (hp : 2≤s)
    (x₁ : 0<X₁) (x₂ : 0<X₂) (y₁ : 0<Y₁) (y₂ : 0<Y₂)
    (v₁ : Y₁=X₁*V₁) (v₂ : Y₂=X₂*V₂) (d₁ : p∣X₁) (d₂ : p∣X₂)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2)
    (m : 1 < min (p^((tenExcess X₁ Y₁).factorization p)) (p^((tenExcess X₂ Y₂).factorization p))) :
    let T := min (p^((tenExcess X₁ Y₁).factorization p)) (p^((tenExcess X₂ Y₂).factorization p)) * p^7
    X₁ ≡ X₂ [MOD T] ∨ T∣X₁+X₂ := by
  let k := min ((tenExcess X₁ Y₁).factorization p) ((tenExcess X₂ Y₂).factorization p)
  rw [←(pow_right_mono₀ pr.one_le).map_min] at m ⊢
  change 1 < p^k at m
  have kp : 0<k := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at m; omega
  rw [←pow_add]
  exact excess_spacing_pow pr hp x₁ x₂ y₁ y₂ v₁ v₂ d₁ d₂ g₁ g₂ kp
    (min_le_left _ _) (min_le_right _ _)

theorem excess_spacing (pr : p.Prime) (hp : 2≤s)
    (x₁ : 0<X₁) (x₂ : 0<X₂) (y₁ : 0<Y₁) (y₂ : 0<Y₂)
    (v₁ : Y₁=X₁*V₁) (v₂ : Y₂=X₂*V₂) (d₁ : p∣X₁) (d₂ : p∣X₂)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2)
    (m : 1<M) (e₁ : M ≤ p^((tenExcess X₁ Y₁).factorization p))
    (e₂ : M ≤ p^((tenExcess X₂ Y₂).factorization p)) :
    ∃ T : ℕ, M≤T ∧ (X₁ ≡ X₂ [MOD T] ∨ T∣X₁+X₂) := by
  have lower := le_min e₁ e₂
  exact ⟨_,lower.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos pr.pos)),
    excess_spacing_min pr hp x₁ x₂ y₁ y₂ v₁ v₂ d₁ d₂ g₁ g₂ (m.trans_le lower)⟩

private theorem bucket_unique {A B M T : ℕ} (mp : 0<M) (mt : M≤T)
    (b : A/M=B/M) (c : A ≡ B [MOD T]) : A=B := by
  have ra := Nat.mod_add_div A M
  have rb := Nat.mod_add_div B M
  have e : A%M ≡ B%M [MOD T] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (M*(A/M)))
    rw [ra,b,rb]
    exact c
  have u := e.eq_of_lt_of_lt ((Nat.mod_lt _ mp).trans_le mt) ((Nat.mod_lt _ mp).trans_le mt)
  rw [b,u] at ra
  exact ra.symm.trans rb

/-- The two residue classes allow at most two distinct centers in any
one bucket of width at most p^(k+7). -/
theorem excess_bucket_pow (pr : p.Prime) (hp : 2≤s)
    (x₁ : 0<X₁) (x₂ : 0<X₂) (x₃ : 0<X₃) (y₁ : 0<Y₁) (y₂ : 0<Y₂) (y₃ : 0<Y₃)
    (v₁ : Y₁=X₁*V₁) (v₂ : Y₂=X₂*V₂) (v₃ : Y₃=X₃*V₃)
    (d₁ : p∣X₁) (d₂ : p∣X₂) (d₃ : p∣X₃)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2) (g₃ : 2*V₃+(s-2)=s*X₃^2)
    (kp : 0<k) (e₁ : k ≤ (tenExcess X₁ Y₁).factorization p)
    (e₂ : k ≤ (tenExcess X₂ Y₂).factorization p) (e₃ : k ≤ (tenExcess X₃ Y₃).factorization p)
    (mp : 0<M) (mt : M≤p^(k+7)) (b₁ : X₁/M=X₂/M) (b₂ : X₂/M=X₃/M) :
    X₁=X₂ ∨ X₁=X₃ ∨ X₂=X₃ := by
  rcases excess_spacing_pow pr hp x₁ x₂ y₁ y₂ v₁ v₂ d₁ d₂ g₁ g₂ kp e₁ e₂ with c|c
  · exact .inl (bucket_unique mp mt b₁ c)
  rcases excess_spacing_pow pr hp x₁ x₃ y₁ y₃ v₁ v₃ d₁ d₃ g₁ g₃ kp e₁ e₃ with d|d
  · exact .inr (.inl (bucket_unique mp mt (b₁.trans b₂) d))
  have h := (Nat.modEq_zero_iff_dvd.mpr c).trans (Nat.modEq_zero_iff_dvd.mpr d).symm
  exact .inr (.inr (bucket_unique mp mt b₂ (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)))

theorem excess_bucket (pr : p.Prime) (hp : 2≤s)
    (x₁ : 0<X₁) (x₂ : 0<X₂) (x₃ : 0<X₃) (y₁ : 0<Y₁) (y₂ : 0<Y₂) (y₃ : 0<Y₃)
    (v₁ : Y₁=X₁*V₁) (v₂ : Y₂=X₂*V₂) (v₃ : Y₃=X₃*V₃)
    (d₁ : p∣X₁) (d₂ : p∣X₂) (d₃ : p∣X₃)
    (g₁ : 2*V₁+(s-2)=s*X₁^2) (g₂ : 2*V₂+(s-2)=s*X₂^2) (g₃ : 2*V₃+(s-2)=s*X₃^2)
    (m : 1<M) (e₁ : M ≤ p^((tenExcess X₁ Y₁).factorization p))
    (e₂ : M ≤ p^((tenExcess X₂ Y₂).factorization p))
    (e₃ : M ≤ p^((tenExcess X₃ Y₃).factorization p))
    (b₁ : X₁/M=X₂/M) (b₂ : X₂/M=X₃/M) : X₁=X₂ ∨ X₁=X₃ ∨ X₂=X₃ := by
  let a := (tenExcess X₁ Y₁).factorization p
  let b := (tenExcess X₂ Y₂).factorization p
  let c := (tenExcess X₃ Y₃).factorization p
  let k := min a (min b c)
  have mk : M≤p^k := by
    unfold k
    rw [(pow_right_mono₀ pr.one_le).map_min,(pow_right_mono₀ pr.one_le).map_min]
    exact le_min e₁ (le_min e₂ e₃)
  have kp : 0<k := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at mk; omega
  exact excess_bucket_pow pr hp x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ v₃ d₁ d₂ d₃ g₁ g₂ g₃ kp
    (min_le_left _ _) ((min_le_right a (min b c)).trans (min_le_left _ _))
    ((min_le_right a (min b c)).trans (min_le_right _ _)) (by omega)
    (mk.trans (Nat.pow_le_pow_right pr.pos (by omega))) b₁ b₂

#print axioms excess_spacing
#print axioms excess_bucket_pow
#print axioms excess_bucket

end ErdosWoods.Three.Benelux
