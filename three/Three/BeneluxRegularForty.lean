import Three.BeneluxRegularOddJumps

/-! # Individual Jacobi signs constrain the odd center modulo forty -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular
open scoped NumberTheorySymbols

private theorem jacobi_of_support {u v : ℤ} {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, (p:ℤ) ∣ u-v) : J(u | n) = J(v | n) := by
  have expand (z : ℤ) : J(z | n) = (n.primeFactorsList.map fun p => J(z | p)).prod := by
    have hs := jacobiSym.list_prod_right (a:=z) (l:=n.primeFactorsList)
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
    rwa [Nat.prod_primeFactorsList hn.ne'] at hs
  rw [expand, expand]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr
    (h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))).symm

private theorem sign_endpoint {U : ℕ} {R t : ℤ}
    (odd : t.natAbs%8=1) (res : t ∣ (U:ℤ)-1) (one : (U:ℤ) ≡ 1 [ZMOD 5])
    (localD : ∀ p ∈ U.primeFactors, (p:ℤ) ∣ 5+2*t*R^4)
    (bad : U%8=5 ∨ (0≤t ∧ U%8=7) ∨ (t<0 ∧ U%8=3)) : False := by
  have j : J(5 | U)=J(-(2*t*R^4) | U) := jacobi_of_support (by omega) (by simpa using localD)
  have a := jacobiSym.quadratic_reciprocity_if (by decide : 5%2=1) (by omega : U%2=1)
  rw [ite_eq_right (by omega),Nat.cast_ofNat,jacobiSym.mod_left' one,jacobiSym.one_left] at a
  have b := jacobiSym.quadratic_reciprocity_if (by omega : t.natAbs%2=1) (by omega : U%2=1)
  have c : (U:ℤ) ≡ 1 [ZMOD (t.natAbs:ℤ)] := by
    rw [Int.natCast_natAbs]
    exact (Int.modEq_iff_dvd.mpr (by simpa using res : |t| ∣ (U:ℤ)-1)).symm
  rw [ite_eq_right (by omega),jacobiSym.mod_left' c,jacobiSym.one_left,Int.natCast_natAbs] at b
  rw [←a,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,
    jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight] at j
  have z : J(R | U)^4≥0 := by positivity
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at b
    rw [←b] at j
    split_ifs at j <;> omega
  rw [abs_of_nonpos h,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four] at b
  split_ifs at b j <;> first | omega | nlinarith

private theorem bad_endpoint {X R t : ℤ} {U : ℕ}
    (odd : t.natAbs%8=1) (d : t ∣ X^2+1) (o : X%2=1)
    (ex : (U:ℤ)=1+(t*R^4+X^2+1)*X*(X+1))
    (ro : R%2=1) (pr : ∀ p ∈ U.primeFactors, (p:ℤ)∣X-1)
    (low : X%8=1 ∨ X%8=3) (five : X%5=4) : False := by
  let H := t*R^4+X^2+1
  have h : t∣H := by unfold H;rw [add_assoc];exact dvd_add (dvd_mul_right _ _) d
  change (U:ℤ)=1+H*X*(X+1) at ex
  have res : t ∣ (U:ℤ)-1 := by
    rw [ex,add_sub_cancel_left];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have one : (U:ℤ) ≡ 1 [ZMOD 5] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,ex,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (by omega) _
  apply sign_endpoint (R:=R) odd res one
  · intro p hp
    have v : (p:ℤ)∣(U:ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    have a : (p:ℤ)∣(U:ℤ)-(5+2*t*R^4) := by
      apply (pr p hp).trans
      refine ⟨H*(X+2)+2*(X+1),?_⟩
      rw [ex]; unfold H; ring
    exact (dvd_sub_right v).mp a
  have r : R^4 ≡ 1 [ZMOD 8] := by
    rcases (show R ≡ 1 [ZMOD 8] ∨ R ≡ 3 [ZMOD 8] ∨ R ≡ 5 [ZMOD 8] ∨ R ≡ 7 [ZMOD 8] by
      simp only [Int.ModEq];omega) with a|a|a|a <;> exact (a.pow 4).trans (by decide)
  have step (v w : ℤ) (y : X ≡ v [ZMOD 8]) (z : t ≡ w [ZMOD 8]) :
      (U:ℤ) ≡ 1+(w*1+v^2+1)*v*(v+1) [ZMOD 8] := by
    rw [ex]
    exact (((((z.mul r).add (y.pow 2)).add_right 1).mul y).mul (y.add_right 1)).add_left 1
  rcases (show X ≡ 1 [ZMOD 8] ∨ X ≡ 3 [ZMOD 8] by simp only [Int.ModEq];omega) with a|a <;>
    rcases (show (0≤t ∧ t ≡ 1 [ZMOD 8]) ∨ (t<0 ∧ t ≡ 7 [ZMOD 8]) by simp only [Int.ModEq];omega)
      with ⟨_,b⟩|⟨_,b⟩ <;> have z := step _ _ a b <;> rw [Int.ModEq] at z <;> omega

theorem odd_forty {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (ox : (x+1)%2=1) (os : s%2=1) :
    (x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39 := by
  have f := (odd_jumps hx lt same left right ex cop rp sp mid gap ox os).2.1
  rw [Nat.ModEq,Nat.pow_mod] at f
  have ff : (x+1)%5=1 ∨ (x+1)%5=4 := by
    have hn : (x+1)%5<5 := by omega
    interval_cases h : (x+1)%5 <;> simp at f ⊢
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,rad,div⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  obtain ⟨o,hs,ro⟩ := odd_half hx lt ex mid gap ox os e
  have data : t.natAbs%8=1 ∧ t∣((x+1:ℕ):ℤ)^2+1 := by
    rw [ex] at e ox ⊢
    rcases le_total 0 t with p|p
    · obtain ⟨h,d,_⟩ := second_seed (t:=t.natAbs) (by omega) rp sp cop ox (by
        push_cast at e;zify;rw [abs_of_nonneg p]; linarith only [e])
      rw [Int.natCast_natAbs,abs_of_nonneg p] at d
      exact ⟨h,d⟩
    obtain ⟨h,d,_⟩ := second_seed (t:=t.natAbs) (by omega) sp rp cop.symm
      (by rw [mul_comm];exact ox) (by
        push_cast at e;zify;rw [abs_of_nonpos p]; linarith only [e])
    rw [Int.natCast_natAbs,abs_of_nonpos p,neg_dvd,mul_comm S R] at d
    exact ⟨h,d⟩
  have u : (U:ℤ)=1+(s:ℤ)*((x+1:ℕ):ℤ)*(((x+1:ℕ):ℤ)+1) := by
    have g : U=1+s*(x+1)*((x+1)+1) := by
      apply Nat.eq_of_mul_eq_mul_left hx
      linarith only [gap,l,Nat.sub_add_cancel lt.le]
    exact_mod_cast g
  have w : (W:ℤ)=1+(s:ℤ)*(-((x+1:ℕ):ℤ))*(-((x+1:ℕ):ℤ)+1) := by
    have g : W=1+s*(x+1)*x := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
      linarith only [gap,r,Nat.sub_add_cancel lt.le]
    zify at g;push_cast;linarith only [g]
  rw [hs] at u w
  have l0 : (x+1)%5=4 → ¬ ((x+1)%8=1 ∨ (x+1)%8=3) := by
    intro q v
    apply bad_endpoint data.1 data.2 (by omega) u ro _ (by omega) (by omega)
    intro p hp
    have a : p ∈ y.primeFactors := Nat.primeFactors_mono (show U∣y from ⟨x,by rw [l,mul_comm]⟩)
      (by omega) hp
    rw [←(show x.primeFactors=y.primeFactors from same 0 (by decide))] at a
    push_cast;rw [add_sub_cancel_right];exact_mod_cast Nat.dvd_of_mem_primeFactors a
  have r0 : (x+1)%5=1 → ¬ ((x+1)%8=5 ∨ (x+1)%8=7) := by
    intro q v
    apply bad_endpoint (X:= -((x+1:ℕ):ℤ)) (U:=W) data.1 (by rw [neg_sq];exact data.2)
      (by omega) (by rw [neg_sq];exact w) ro _ (by omega) (by omega)
    intro p hp
    have a : p ∈ (y+2).primeFactors := Nat.primeFactors_mono (show W∣y+2 from
      ⟨x+2,by rw [r,mul_comm]⟩) (by omega) hp
    rw [←same 2 (by decide)] at a
    rw [show -((x+1:ℕ):ℤ)-1= -((x+2:ℕ):ℤ) by omega,dvd_neg]
    exact_mod_cast Nat.dvd_of_mem_primeFactors a
  omega

#print axioms odd_forty
end ErdosWoods.Three.Benelux.Regular
