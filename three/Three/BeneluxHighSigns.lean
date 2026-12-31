import Three.BeneluxHighSplit
import Three.BeneluxHighExcess

/-!
# The two possible signs of the fourth-power congruence

The positive sign forces a lower bound on the height of Y, with a
correction by the part exceeding the tenth power. The other sign puts a
size condition on that excess directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.High
variable {X Y V E h δ N G C R n k : ℕ}

private theorem larger (large : 1000≤X) (vp : 0<V) (hp : 0<h) (_np : 0<N)
    (hn : N+δ=h) (ds : δ≤2) (dp : 0<δ) (form : δ*V+N=h*X^2)
    (eq : V=E*C*G) (cg : C^8∣G) (r : R*G=N^4)
    (high : h<R) (v : Y=X*V) : X^73<2^37*Y^19*E^8 := by
  have gp : 0<G := Nat.pos_of_mul_pos_left (eq ▸ vp : 0<E*C*G)
  have ec : 0<E*C := Nat.pos_of_mul_pos_right (eq ▸ vp : 0<E*C*G)
  have xp : 0<X := by omega
  have g3 : G<h^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le h)
    calc
      _ < R*G := Nat.mul_lt_mul_of_pos_right high gp
      _ = N^4 := r
      _ ≤ h^4 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have mass : V^8≤E^8*h^27 := by
    rw [eq,mul_pow,mul_pow,mul_assoc]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ G*G^8 := Nat.mul_le_mul_right _ (Nat.le_of_dvd gp cg)
      _ = G^9 := by ring
      _ ≤ _ := by rw [show h^27=(h^3)^9 by ring];exact Nat.pow_le_pow_left g3.le _
  have near : h*(100*X^2)<201*V := by
    have t := Nat.mul_le_mul_right V ds
    linarith only [form,t,hn,hp,Nat.zero_le δ,Nat.mul_le_mul_left h
      (show 202≤X^2 by nlinarith)]
  have z : (100*X^2)^27<201^27*V^19*E^8 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (h^27))
    calc
      _ = (h*(100*X^2))^27 := by ring
      _ < (201*V)^27 := Nat.pow_lt_pow_left near (by decide)
      _ = 201^27*V^19*V^8 := by ring
      _ ≤ 201^27*V^19*(E^8*h^27) := Nat.mul_le_mul_left _ mass
      _ = _ := by ring
  have small : X^54<2^37*V^19*E^8 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (100^27))
    rw [mul_pow,←pow_mul] at z
    exact z.trans_le (by
      rw [←mul_assoc,←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide +kernel)))
  rw [v,mul_pow,show 73=19+54 by decide,pow_add,mul_left_comm (2^37),mul_assoc (X^19)]
  exact Nat.mul_lt_mul_of_pos_left small (by positivity)

private theorem smaller (large : 1000≤X) (vp : 0<V) (high : 512≤h) (np : 0<N)
    (cp : 0<C) (gp : 0<G) (rp : 0<R) (hn : N+δ=h) (ds : δ≤2)
    (form : δ*V+N=h*X^2) (eq : V=E*C*G) (nn : N=C^2*n)
    (r : R*G=N^4) (kp : 0<k) (kt : δ^4*(E*C)=R+k*h) :
    C≤R+2*k ∧ k*C*n≤16*E ∧ X^2*R≤3*E*C*h^3 ∧ h≤2*C^2*n ∧ G<8*X^2 := by
  have ec : 0<E*C := Nat.pos_of_mul_pos_right (eq ▸ vp : 0<E*C*G)
  have hp : 0<h := by omega
  have d4 : δ^4≤16 := Nat.pow_le_pow_left ds 4
  have base : R+δ*k+k*(C^2*n) = δ^4*(E*C) := by
    rw [kt,←nn,←hn];ring
  have cd : C∣R+δ*k := by
    have left : C∣k*(C^2*n) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self C (by decide : 2≠0)) _) _
    apply (Nat.dvd_add_iff_left left).mpr
    rw [base];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ha : h*X^2≤3*V := by
    have a := Nat.mul_le_mul_right V ds
    have b := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 2≤X by omega) 2)
    linarith only [a,b,form,hn,Nat.zero_le δ]
  refine ⟨(Nat.le_of_dvd (by positivity) cd).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ds) _),?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ cp
    calc
      _ = k*(C^2*n) := by ring
      _ ≤ δ^4*(E*C) := by rw [←base];omega
      _ ≤ 16*(E*C) := Nat.mul_le_mul_right _ d4
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = h*X^2*R := by ring
      _ ≤ 3*V*R := Nat.mul_le_mul_right _ ha
      _ = 3*E*C*N^4 := by rw [eq,←r];ring
      _ ≤ 3*E*C*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  · rw [mul_assoc,←nn]
    omega
  · have big : h < δ^4*(E*C) := by rw [kt]; have := Nat.le_mul_of_pos_left h kp; omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le h)
    calc
      _ < δ^4*(E*C)*G := Nat.mul_lt_mul_of_pos_right big gp
      _ = δ^3*(δ*V) := by rw [eq];ring
      _ ≤ 8*(h*X^2) := Nat.mul_le_mul (Nat.pow_le_pow_left ds 3) (by omega)
      _ = _ := by ring

/-- The alternative with a smaller numerator preserves the common factor C. -/
def Small (X Y E : ℕ) : Prop :=
  ∃ C h n k R : ℕ, 0<C ∧ 0<n ∧ 0<k ∧ 0<R ∧ R≤n^4 ∧
    C≤R+2*k ∧ k*C*n≤16*E ∧ X^2*R≤3*E*C*h^3 ∧ h≤2*C^2*n ∧
    highPart X Y∣C ∧ highPart X Y^8<8*X^2

private theorem signs (large : 1000≤X) (vp : 0<V) (v : Y=X*V)
    (e : E=tenExcess X Y) (fresh : ¬V∣X^8) (high : 512≤h) (hn : N+δ=h)
    (cop : h.Coprime δ) (form : δ*V+N=h*X^2) (ds : δ≤2) (dp : 0<δ) :
    X^4 ≤ 9*E^2*h^7 ∧ (X^73<2^37*Y^19*E^8 ∨ Small X Y E) := by
  have xp : 0<X := by omega
  obtain ⟨G,C,gp,cp,eq,gx,cx,cg,pc,_⟩ := split_center xp vp v
    (e.trans (tenExcess_center xp v))
  obtain ⟨n,R,np,rp,nn,r,u,congr,ne⟩ := reduced vp (by omega) eq gp cp gx cx cg hn cop form fresh
  have hp : 0<h := by omega
  constructor
  · have cn : C^2≤h := (Nat.le_mul_of_pos_right _ np).trans (by omega)
    have gn : G≤h^4 := (Nat.le_mul_of_pos_left _ rp).trans
      (r.le.trans (Nat.pow_le_pow_left (by omega) _))
    have ha : h*X^2≤3*V := by
      have a := Nat.mul_le_mul_right V ds
      have b := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 2≤X by omega) 2)
      linarith only [a,b,form,hn,Nat.zero_le δ]
    apply le_of_mul_le_mul_left _ (by positivity : 0<h^2)
    calc
      _ = (h*X^2)^2 := by ring
      _ ≤ (3*V)^2 := Nat.pow_le_pow_left ha _
      _ = 9*E^2*C^2*G^2 := by rw [eq];ring
      _ ≤ 9*E^2*h*(h^4)^2 := by gcongr
      _ = _ := by ring
  rcases lt_or_gt_of_ne ne with low|up
  · obtain ⟨k,kx⟩ := (Nat.modEq_iff_dvd' low.le).mp congr
    have kp : 0<k := by by_contra! z;rw [show k=0 by omega,mul_zero] at kx;omega
    have kt : δ^4*(E*C)=R+k*h := by rw [mul_comm k];omega
    obtain ⟨b,c,d,a,g⟩ := smaller large vp high (by omega) cp gp rp hn ds form eq nn r kp kt
    refine Or.inr ⟨C,h,n,k,R,cp,np,kp,rp,u,b,c,d,a,pc,?_⟩
    exact lt_of_le_of_lt (Nat.le_of_dvd gp ((pow_dvd_pow_of_dvd pc _).trans cg)) g
  · have add := Nat.le_of_dvd (show 0<R-δ^4*(E*C) by omega)
      ((Nat.modEq_iff_dvd' up.le).mp congr.symm)
    have pos : 0<δ^4*(E*C) := Nat.mul_pos (by positivity)
      (Nat.pos_of_mul_pos_right (eq ▸ vp : 0<E*C*G))
    exact Or.inl (larger large vp hp (by omega) hn ds dp form eq cg r (by omega) v)

theorem alternatives {s : ℕ} (large : 1000≤X) (vp : 0<V) (v : Y=X*V)
    (e : E=tenExcess X Y) (fresh : ¬V∣X^8) (lo : 1155≤s) (gap : 2*V+(s-2)=s*X^2) :
    X^4 ≤ 9*E^2*s^7 ∧ (X^73<2^37*Y^19*E^8 ∨ Small X Y E) := by
  by_cases even : 2∣s
  · have f : 1*V+(s/2-1)=(s/2)*X^2 := by
      rw [show s=2*(s/2) by omega,mul_assoc] at gap
      omega
    obtain ⟨a,b⟩ := signs large vp v e fresh (show 512≤s/2 by omega)
      (by omega) (by simp) f (by decide) (by decide)
    exact ⟨a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),b⟩
  exact signs large vp v e fresh (show 512≤s by omega) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) gap (by decide) (by decide)

#print axioms alternatives
end ErdosWoods.Three.Benelux.High
