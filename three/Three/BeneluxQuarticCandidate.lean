import Three.BeneluxQuarticBox
import Three.BeneluxQuarticLarge

/-!
# A finite congruence test under the ratio cap 82/9

If V⁹ divides X⁷³ then D¹⁸ divides N and D⁷³ divides V.
At D=2 let N=2¹⁸ n and V=2⁷³ C. Then n⁴=R C and R ≡ 2
modulo N+1. Moreover X=2⁹ Z for an integer Z and n ≡ Z² modulo 64.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem short_defect {V N D R : ℕ} (vp : 0<V) (np : 0<N)
    (vd : V^18∣N^73) (e : R*V=D*N^4) (co : D.Coprime R)
    (nr : N<R) (ub : N^3<2^163) : D≤4 ∧ D^18∣N ∧ D^73∣V ∧ D^72<N^3 := by
  have dn : D^18∣N := by
    apply (co.pow 18 18).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^72)
    rw [show D^18*N^72=(D*N^4)^18 by ring,←e,mul_pow,
      mul_assoc (R^18),←pow_succ' N 72]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have dv : D^73 ∣ V := by
    apply (co.pow_left 73).dvd_of_dvd_mul_left
    rw [e,show D^73=D*(D^18)^4 by ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dn _)
  have small : D^72 < N^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N*D))
    calc
      _ = N*D^73 := by ring
      _ < R*V := Nat.mul_lt_mul_of_lt_of_le nr (Nat.le_of_dvd vp dv) (by positivity)
      _ = _ := by rw [e];ring
  have dd : D≤4 := by
    by_contra! bad
    exact (small.trans ub).not_ge ((by decide +kernel : (2:ℕ)^163≤5^72).trans
      (Nat.pow_le_pow_left (show 5≤D by omega) _))
  exact ⟨dd,dn,dv,small⟩

def ScanCandidate : Prop :=
  ∃ n C R Z : ℕ, 512≤n ∧ n<2^25 ∧ 0<C ∧ Nat.Coprime 2 R ∧ n^4=R*C ∧
    n^4%(2^18*n+1)=2*C ∧ n%64=Z^2%64

private theorem square_residue {X n C h : ℕ} (hn : 2^18*n+1=h)
    (form : 2^73*C+2^18*n=h*X^2) : ∃ Z : ℕ, n%64=Z^2%64 := by
  have dv : 2^18∣X^2 := by
    have e : 2^18∣h*X^2 := by
      rw [←form]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) (dvd_mul_right _ _)
    rw [←hn,add_mul,one_mul] at e
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mpr e
  have dx : 2^9∣X := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (by rw [←pow_mul];exact dv)
  obtain ⟨Z,rfl⟩ := dx
  have f : 2^55*C+n=h*Z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2^18)
    rw [mul_add,←mul_assoc,←pow_add,show 18+55=73 by decide,form,mul_pow,←pow_mul,
      show 9*2=18 by decide,mul_left_comm]
  refine ⟨Z,?_⟩
  change n≡Z^2 [MOD 64]
  calc
    n ≡ 2^55*C+n [MOD 64] := by simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod]
    _ = h*Z^2 := f
    _ ≡ Z^2 [MOD 64] := by
      have one : h≡1 [MOD 64] := by rw [←hn];simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod]
      simpa only [one_mul] using one.mul_right (Z^2)

private theorem defect_two {N R X V h : ℕ} (hn : N+1=h) (form : V+N=h*X^2)
    (co : Nat.Coprime 2 R) (dv : R∣N^4) (c : R≡2 [MOD h])
    (l : h+2≤R) (e : R*V=2*N^4) (hi : 2^72<N^3)
    (dn : 2^18∣N) (dp : 2^73∣V) (vp : 0<V) (lim : h^3 < 2^95*X) : ScanCandidate := by
  obtain ⟨low,high,small⟩ := quartic_box hn form co dv c l e hi (Nat.le_of_dvd vp dp) lim
  obtain ⟨n,rfl⟩ := dn
  obtain ⟨C,rfl⟩ := dp
  obtain ⟨Z,sq⟩ := square_residue hn form
  have id : n^4=R*C := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2^73)
    calc
      _ = 2*(2^18*n)^4 := by ring
      _ = R*(2^73*C) := e.symm
      _ = _ := by ring
  have sm : 2*C<h := by
    have u := Nat.mul_le_mul_left h (Nat.pow_le_pow_left small.le 2)
    omega
  refine ⟨n,C,R,Z,by omega,by omega,by omega,co,id,?_,sq⟩
  rw [hn,id]
  have eq := c.mul_right C
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (show 2*C<h by omega)] at eq

private theorem normalized_candidate {X V B N h δ : ℕ} (high : 512≤h)
    (pos : 0<δ) (small : δ≤2) (hn : N+δ=h) (cop : h.Coprime δ)
    (form : δ*V+N=h*X^2) (xp : 0<X) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (cap : V^9∣X^73) (ub : h^3<2^163) (lim : h^3<2^98*X)
    (even : δ=1 → h^3<2^95*X) : ScanCandidate := by
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  have dt : V.gcd (X^2) ∣ N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) δ)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^18∣N^73 := by
    have f : V^18 ∣ (X^2)^73 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 18=9*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 18≤73)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 73)
  obtain ⟨dp,_,_,R,e,co,dv,c,l⟩ := normalized high small hn cop form xp prod fresh
  obtain ⟨dd,dn,big,lt⟩ := short_defect vp np vd e co (by omega)
    ((Nat.pow_le_pow_left (show N≤h by omega) _).trans_lt ub)
  by_cases two : X / X.gcd B=2
  · rw [two] at dn big lt co e c l
    have hd : δ=1 := by
      by_contra bad
      rw [show δ=2 by omega] at cop
      have a := Nat.coprime_two_right.mp cop
      have b := (show 2∣(2:ℕ)^18 by decide).trans dn
      rw [Nat.odd_iff] at a
      omega
    subst δ
    simp only [one_mul,one_pow] at form c l
    exact defect_two hn form co dv c l e lt dn big vp (even rfl)
  exact (quartic_large pos small hn form dv c l e (by omega) dd co cop lt
    (Nat.le_of_dvd vp big) ub lim).elim

theorem quartic_candidate {X V B s : ℕ} (xp : 0<X) (lo : 1155≤s)
    (form : 2*V+(s-2)=s*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (cap : V^9∣X^73) (ub : s^3<2^163) (lim : s^3<2^98*X) : ScanCandidate := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    have le := Nat.pow_le_pow_left (show h≤s by omega) 3
    apply normalized_candidate (by omega : 512≤h) (by decide : 0<1) (by decide)
      (by omega) (by simp) f xp prod fresh cap (le.trans_lt ub) (le.trans_lt lim)
    intro _
    rw [eq,mul_pow,show 98=3+95 by decide,pow_add,mul_assoc] at lim
    exact Nat.lt_of_mul_lt_mul_left lim
  exact normalized_candidate (by omega : 512≤s) (by decide : 0<2) (by decide)
    (by omega) (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) form xp prod fresh
    cap ub lim (by omega)

#print axioms quartic_candidate
end ErdosWoods.Three.Benelux.Dividing.Tenth
