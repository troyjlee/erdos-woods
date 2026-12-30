import Three.BeneluxTwentyFiveLocal

/-! # Exclusion of the exceptional ninth-power parameter 25 -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Shared
namespace TwentyFive

private theorem jump {a b A B U W : ℕ} (ap : 0<a) (bp : 0<b) (up : 0<U) (wp : 0<W)
    (l : A=a*U) (s : a.primeFactors=A.primeFactors)
    (big : ¬A ∣ a^6) (odd : ¬2 ∣ U) (sep : a+2=b ∨ b+2=a) (prod : B=U*W) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p ∣ a*b ∧ p ∣ B ∧
      (a*b).factorization p + 3 ≤ B.factorization p := by
  obtain ⟨p,hp,d,h⟩ := high_factor ap (l.symm ▸ Nat.mul_pos ap up) s big
  have fp := hp.factorization_pos_of_dvd ap.ne' d
  rw [l,Nat.factorization_mul ap.ne' up.ne',Finsupp.add_apply] at h
  have du : p ∣ U := by
    by_contra missing
    rw [Nat.factorization_eq_zero_of_not_dvd missing] at h
    omega
  have ne : p≠2 := by rintro rfl;exact odd du
  have nd : ¬p ∣ b := by
    intro e
    have t : p ∣ 2 := by
      rcases sep with j|j
      · exact (Nat.dvd_add_iff_right d).mpr (j ▸ e)
      · exact (Nat.dvd_add_iff_right e).mpr (j ▸ d)
    exact ne ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp t).symm
  rw [prod]
  refine ⟨p,hp,ne,dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left du _,?_⟩
  rw [Nat.factorization_mul ap.ne' bp.ne',Nat.factorization_mul up.ne' wp.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd]
  omega

private theorem identities {X Y T M V s : ℤ} (tp : 0<T) (x : X^2=T+1)
    (y : Y^2=M*T+1) (m : Y=X*V) (v : 2*V=2+s*T)
    (z : (2*X^2+2-s)^2=25*V) :
    P s T=4*M ∧ T*Q s T=4*M*(s-9) := by
  have e : P s T = 4*M := by
    apply mul_right_cancel₀ tp.ne'
    have c : (T+1)*(2+s*T)^2=4*(M*T+1) := by
      rw [←x,←v,←y,m];ring
    unfold P
    linarith only [c]
  refine ⟨e,?_⟩
  rw [←e]
  rw [x] at z
  unfold P Q
  linarith only [z,v]

theorem impossible {x y s V U W : ℕ} (hx : 0<x) (lt : x<y) (l : y=x*U)
    (m : y+1=(x+1)*V) (r : y+2=(x+2)*W) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    {p : ℕ} (hp : p.Prime) (ne : p≠2) (pt : p ∣ x*(x+2)) (ps : p ∣ s+1)
    (val : (x*(x+2)).factorization p + 3 ≤ (U*W).factorization p) :
    (2*((x:ℤ)+1)^2+2-s)^2≠25*(V:ℤ) := by
  intro z
  have tp : 0<x*(x+2) := by positivity
  have wp : 0<U*W := Nat.mul_pos (Nat.pos_of_mul_pos_left (l ▸ (show 0<y by omega)))
    (Nat.pos_of_mul_pos_left (r ▸ (show 0<y+2 by omega)))
  have ym : (y+1)^2=U*W*(x*(x+2))+1 := by
    have d := congrArg₂ (fun a b : ℕ => a*b) l r
    linarith only [d]
  have v : 2*V=2+s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [m,gap,Nat.sub_add_cancel lt.le]
  have xeq : (x+1)^2=x*(x+2)+1 := by ring
  have ids := identities (X:=↑(x+1:ℕ)) (Y:=↑(y+1:ℕ)) (T:=↑(x*(x+2):ℕ))
    (M:=↑(U*W:ℕ)) (V:=↑V) (s:=↑s) (by exact_mod_cast tp) (by exact_mod_cast xeq)
    (by exact_mod_cast ym) (by exact_mod_cast m) (by exact_mod_cast v) (by push_cast;exact z)
  have dv : p^3 ∣ U*W := (hp.pow_dvd_iff_le_factorization wp.ne').mpr (by omega)
  have h := cancel hp wp tp val ids.2
  apply obstruction hp ne (by exact_mod_cast ps) (Int.natCast_dvd_natCast.mpr pt) _ h
  rw [ids.1]
  exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _

end TwentyFive

theorem no_twenty_five {x y s V : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    (2*((x:ℤ)+1)^2+2-s)^2≠25*(V:ℤ) := by
  have hi := dividing_start hx lt same l ⟨V,m⟩ r
  obtain ⟨a,b⟩ := Dividing.endpoint_six (by omega) lt same l ⟨V,m⟩ r
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,c,f⟩ := endpoint_support hx lt (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset l r gap
  by_cases u : 2 ∣ U
  · have w := Nat.prime_two.coprime_iff_not_dvd.mp (c.of_dvd_left u)
    obtain ⟨p,hp,ne,pt,pu,j⟩ := TwentyFive.jump (by omega) hx (by omega) (by omega)
      r (same 2 (by decide)) b w (.inr rfl) (mul_comm U W)
    rw [mul_comm (x+2)] at j pt
    exact TwentyFive.impossible hx lt l m r gap hp ne pt (f p hp pu).1 j
  obtain ⟨p,hp,ne,pt,pu,j⟩ := TwentyFive.jump hx (show 0<x+2 by omega) (by omega) (by omega)
    l (same 0 (by decide)) a u (.inl rfl) (rfl : U*W=U*W)
  exact TwentyFive.impossible hx lt l m r gap hp ne pt (f p hp pu).1 j

#print axioms no_twenty_five
end ErdosWoods.Three.Benelux.Shared
