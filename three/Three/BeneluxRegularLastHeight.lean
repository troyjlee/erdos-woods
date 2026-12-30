import Three.BeneluxRegularWindow

/-! # Removing the multiple-of-sixty exception

In the first orbit at an even center, the index is at least nineteen.
There are just three possible indices below thirty-nine. These need a
separate check only for the odd parameters below 264. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
namespace ErdosWoods.Three.Benelux.Regular

private theorem few : ∀ i : Fin 132,
    let t := 2*i.val+1
    t%8=1 ∨ t%8=7 → ∀ j : Fin 3,
      let k := if j.val=0 then 19 else if j.val=1 then 29 else 31
      let u := (pair t 1 k).1
      u.sqrt^2 ≠ u := by
  decide +kernel

private theorem first_lower {R S t : ℕ} (odd : t%2=1) (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (div : 10∣R*S)
    (eq : (R^2)^2+t=(S^2)^2+t*R^2*S^2) :
    t=1 ∨ (2^297<R*S ∧ (4*t^2)^117<R^16 ∧ (4*t^2)^117<S^16) := by
  obtain ⟨k,b,kp,j⟩ := long_index odd rp sp cop div eq
  have ne : k≠11 := by rintro rfl;exact eleven_odd odd (congrArg Prod.fst b)
  have k0 : 19≤k := by omega
  obtain ⟨a,n,g,d⟩ := parity odd rp sp cop eq
  have low : t%16=1 ∨ t%16=15 := by
    rcases d with h|h|h
    · omega
    · omega
    have u : R^2%2=S^2%2 := by have := h.2.2.1;omega
    rw [Nat.pow_mod,Nat.pow_mod S] at u
    have z := Nat.prime_two.dvd_mul.mp (by omega : 2∣R*S)
    have p : ¬(2∣R ∧ 2∣S) := fun h =>
      Nat.prime_two.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
    rcases (show R%2=0 ∧ S%2=1 ∨ R%2=1 ∧ S%2=0 by omega) with ⟨i,j⟩|⟨i,j⟩ <;>
      rw [i,j] at u <;> contradiction
  by_cases u : t=1
  · exact .inl u
  right
  have tl : 15≤t := by omega
  have kl : 264≤t ∨ 39≤k := by
    by_contra! z
    have check := few ⟨t/2,by omega⟩
    dsimp only at check
    rw [show 2*(t/2)+1=t by omega] at check
    specialize check (by omega)
    rcases (show k=19 ∨ k=29 ∨ k=31 by omega) with h|h|h
    · specialize check 0
      rw [h] at b
      change (pair t 1 19).1.sqrt^2 ≠ (pair t 1 19).1 at check
      rw [b] at check; simp at check
    · specialize check 1
      rw [h] at b
      change (pair t 1 29).1.sqrt^2 ≠ (pair t 1 29).1 at check
      rw [b] at check; simp at check
    specialize check 2
    rw [h] at b
    change (pair t 1 31).1.sqrt^2 ≠ (pair t 1 31).1 at check
    rw [b] at check; simp at check
  have hp : 2^297 ≤ t^(2*(k-1)+1) := by
    rcases kl with h|h
    · exact (show (2:ℕ)^297≤264^37 by decide).trans
        ((Nat.pow_le_pow_left h 37).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (show (2:ℕ)^297≤15^77 by decide).trans
      ((Nat.pow_le_pow_left tl 77).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have fast (u : ℕ) :
      t^(2*u+2)<(pair t 1 (u+1)).1 ∧ t^(2*u+1)<(pair t 1 (u+1)).2 := by
    induction u with
    | zero => norm_num [pair];nlinarith
    | succ u ih =>
      rw [pair_step]
      have f : t^(2*u.succ+1)<(pair t 1 (u+1)).2+t*(pair t 1 (u+1)).1 := by
        rw [show 2*u.succ+1=2*u+2+1 by omega,pow_succ']
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih.1 (by omega : 0<t)) (Nat.le_add_left _ _)
      refine ⟨?_,f⟩
      rw [show 2*u.succ+2=2*u.succ+1+1 by omega,pow_succ']
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left f (by omega : 0<t)) (Nat.le_add_left _ _)
  have v := fast (k-1)
  rw [show k-1+1=k by omega,b] at v
  have r : t^(2*(k-1)+1)<R^2 :=
    (Nat.pow_le_pow_right (by omega : 0<t) (by omega : 2*(k-1)+1 ≤ 2*(k-1)+2)).trans_lt v.1
  have bound (z : ℕ) (dz : t^(2*(k-1)+1)<z^2) : (4*t^2)^117<z^16 := by
    have a : t^37<z^2 := (Nat.pow_le_pow_right (by omega : 0<t) (by omega : 37≤2*(k-1)+1)).trans_lt dz
    calc
      _ ≤ (t^37)^8 := by
        rw [mul_pow,←pow_mul,←pow_mul,show 37*8=62+2*117 by decide,pow_add]
        exact Nat.mul_le_mul_right _ ((show (4:ℕ)^117≤15^62 by decide).trans (Nat.pow_le_pow_left tl _))
      _ < _ := by rw [show 16=2*8 by decide,pow_mul];exact Nat.pow_lt_pow_left a (by decide)
  refine ⟨?_,bound R r,bound S v.2⟩
  have h := Nat.mul_lt_mul_of_lt_of_le (hp.trans_lt r) (hp.trans v.2.le) (show 0<S^2 by positivity)
  rw [←pow_two (2^297),←mul_pow] at h
  exact lt_of_not_ge (fun q => h.not_ge (Nat.pow_le_pow_left q 2))


theorem first_height {R S : ℕ} {t : ℤ} (rp : 1<R) (sp : 1<S)
    (cop : R.Coprime S) (high : 60∣R*S)
    (eq : (R:ℤ)^4-S^4=t*(((R*S:ℕ):ℤ)^2-1)) :
    (4*t^2-25).natAbs=21 ∨ 2^297<R*S ∧ (4*t^2-25).natAbs^117<R^16 := by
  have q := even_multiple rp sp cop (by omega) eq
  have o : t.natAbs%2=1 := by omega
  by_cases h : t.natAbs=1
  · rcases (show t=1 ∨ t= -1 by omega) with rfl|rfl <;> left <;> decide
  have g : t.natAbs=1 ∨ 2^297<R*S ∧ (4*t.natAbs^2)^117<R^16 := by
    rcases le_total 0 t with p|p
    · rcases first_lower o rp sp cop (by omega) (by
        push_cast at eq;zify;rw [abs_of_nonneg p];linarith only [eq]) with h|⟨a,b,_⟩
      · exact .inl h
      exact .inr ⟨a,b⟩
    rcases first_lower o sp rp cop.symm (by rw [mul_comm];omega) (by
      push_cast at eq;zify;rw [abs_of_nonpos p];linarith only [eq]) with h|⟨a,_,b⟩
    · exact .inl h
    exact .inr ⟨by rwa [mul_comm],b⟩
  rcases g with h|⟨a,b⟩
  · rcases (show t=1 ∨ t= -1 by omega) with rfl|rfl <;> left <;> decide
  have d : (4*t^2-25).natAbs ≤ 4*t.natAbs^2 := by
    have v : ((4*t.natAbs^2 : ℕ):ℤ)=4*t^2 := by simp
    have := Nat.pow_le_pow_left (by omega : 2≤t.natAbs) 2
    omega
  exact .inr ⟨a,(Nat.pow_le_pow_left d 117).trans_lt b⟩

theorem even_jumps {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (even : 2∣x+1) :
    60 ∣ x+1 ∧ 2^297<x+1 ∧ (¬y ∣ x^59) ∧ (¬y+2 ∣ (x+2)^59) ∧ ¬(y ∣ x^118 ∧ y+2 ∣ (x+2)^118) := by
  have high := sixty hx lt same left right ex cop rp sp mid gap even
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,rad,div⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left rp 8]
  rcases first_height (t:=t) rp sp cop (ex ▸ high) (by rw [←ex];exact e) with a|a
  · rw [a] at div
    obtain ⟨up,wp,co,pr⟩ := Shared.endpoint_support (s:=2*s) hx lt
      (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r
      (by rw [gap];ring)
    have only (p : ℕ) (hp : p.Prime) (d : p∣U*W) : p=7 := by
      have h := Nat.mem_primeFactors.mpr ⟨hp,d,by positivity⟩
      have f : p∣21 := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h).trans (rad.trans div)
      have b := (pr p hp d).2
      rcases hp.dvd_mul.mp (show p∣3*7 from f) with k|k
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp k
        rw [this] at b; omega
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp k
    obtain ⟨p,hp,z⟩ := Nat.exists_prime_and_dvd (by omega : U≠1)
    obtain ⟨q,hq,w⟩ := Nat.exists_prime_and_dvd (by omega : W≠1)
    rw [only p hp (dvd_mul_of_dvd_left z W)] at z
    rw [only q hq (dvd_mul_of_dvd_right w U)] at w
    have := Nat.dvd_gcd z w
    rw [co.gcd_eq_one] at this
    omega
  have lb : 4≤(4*t^2-25).natAbs := by
    by_cases h : -3≤t ∧ t≤3
    · obtain ⟨b,c⟩ := h;interval_cases t <;> decide
    have : 64≤4*t^2 := by rcases (show t≤ -4 ∨ 4≤t by omega) with z|z <;> nlinarith
    omega
  refine ⟨high,by rw [ex];exact a.1,?_⟩
  exact of_small_divisor_odd (by decide : 0<58) hx vp l r mid div lb (by rw [←pow_mul];exact a.2)

#print axioms even_jumps
end ErdosWoods.Three.Benelux.Regular
