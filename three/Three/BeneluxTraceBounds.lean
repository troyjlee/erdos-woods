import Three.BeneluxTraceIndex
import Three.BeneluxEvenTrace

/-!
# Height and prime support on the nonregular branch

The first possible index is at least 26. This gives exponent 105 in
the lower bound for both complementary factors and exponent 157 for
the comparison with the common endpoint divisor.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

private theorem rising {z : ℤ} (hz : 0<z) (n : ℕ) :
    0≤U z n ∧ z^n ≤ U z (n+1)-U z n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have p : 0≤U z (n+1) := by linarith only [ih.1,ih.2,pow_pos hz n]
    refine ⟨p,?_⟩
    rw [U.eq_3 z n,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih.2 hz.le,ih.2,
      mul_nonneg hz.le ih.1,pow_pos hz n]

theorem Trace.index {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z n : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣W ∧ Z∣X^2 ∧
      V+W=2*X^4+Z*(X^2-1)^2 ∧
      26≤n ∧ IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (W*(n+1)) ∧
      (X:ℤ)^2=Z*U Z (n+1)*(U Z (n+1)-U Z n) ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤W := by
  obtain ⟨R,S,Z,B,n,r,rs,x,_,zp,ev,s,lt,id,v,w,idx,b,f⟩ := tr
  have pr : (X:ℤ)^2=Z*U Z (n+1)*(U Z (n+1)-U Z n) := by
    rw [f,b]
    have g : X^2=Z*B*R^2 := by rw [←s,x,mul_pow,mul_comm]
    exact_mod_cast g
  have ze := even_trace (by omega) (by exact_mod_cast ev) (by exact_mod_cast eight) pr f
  have ss : (Z:ℤ)*U Z (n+1)=(S:ℤ)^2 := by rw [b];exact_mod_cast s.symm
  have large := Bracket.range (by omega) idx ze.1 ze.2 f ss
  have sq := orbit_class zp ev (by exact_mod_cast eight) pr f
  have zx : Z∣X^2 := by
    rw [x,mul_pow,s]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have bal : Z*B^2=R^4+(X^2-1) := by
    have c : X^2=S^2*R^2 := by rw [x,mul_pow,mul_comm]
    have d : Z*B^2=S^2*B := by rw [s];ring
    rw [Nat.mul_sub] at id
    have xp : 1≤X^2 := by
      have : 0<X := by rw [x];exact Nat.mul_pos (by omega) (by omega)
      exact Nat.pow_pos this
    have sl := Nat.mul_le_mul_left (S^2) lt.le
    omega
  have sum : V+W=2*X^4+Z*(X^2-1)^2 := by
    have c : X^4=R^4*(Z*B)^2 := by rw [←s,x];ring
    generalize X^2-1=t at bal ⊢
    zify at bal v w c ⊢
    rw [v,w,c,show (t:ℤ)=Z*(B:ℤ)^2-R^4 by linarith only [bal]]
    ring
  have gr := (rising (z:=(Z:ℤ)) (by omega) n).2
  rw [f] at gr
  have gr' : Z^n ≤ R^2 := by exact_mod_cast gr
  refine ⟨Z,n,zp,by exact_mod_cast ze.1,by rw [v];exact dvd_mul_right _ _,
    by rw [w];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _,zx,sum,large,
    sq,?_,?_,pr,?_,?_⟩
  · obtain ⟨u,hu⟩ := sq
    refine ⟨u*R^4,?_⟩
    rw [v];linear_combination R^8*hu
  · obtain ⟨u,hu⟩ := sq
    refine ⟨u*Z*B^2,?_⟩
    rw [w];linear_combination Z^2*B^4*hu
  · rw [v,pow_add,pow_one,mul_comm 4 n,pow_mul,show 8=2*4 by rfl,pow_mul]
    exact Nat.mul_le_mul_left Z (Nat.pow_le_pow_left gr' 4)
  · rw [w,pow_add,pow_one,mul_comm 4 n,pow_mul]
    exact Nat.mul_le_mul (by nlinarith only [Nat.pow_le_pow_right zp (by decide : 1≤3)])
      (Nat.pow_le_pow_left (gr'.trans lt.le) 4)

private theorem threshold {Z : ℕ} (hz : 16≤Z) (ev : 16∣Z) :
    (4*Z-25)^157 < (Z^105)^2 := by
  have p : 0<Z := by omega
  by_cases h : Z<64
  · rcases (show Z=16 ∨ Z=32 ∨ Z=48 by omega) with rfl|rfl|rfl <;> decide +kernel
  have a : 4^157<Z^53 := lt_of_lt_of_le (by decide +kernel : (4:ℕ)^157<64^53)
    (Nat.pow_le_pow_left (by omega:64≤Z) 53)
  calc
    _ ≤ (4*Z)^157 := Nat.pow_le_pow_left (Nat.sub_le _ _) 157
    _ < _ := by
      rw [mul_pow,←pow_mul,show 105*2=53+157 by rfl,pow_add]
      exact Nat.mul_lt_mul_of_pos_right a (by positivity)

theorem Trace.bounds157 {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣W ∧ Z∣X^2 ∧
      V+W=2*X^4+Z*(X^2-1)^2 ∧ (4*Z-25)^157<V^2 ∧ (4*Z-25)^157<W^2 ∧
      Z^105≤V ∧ Z^105≤W := by
  obtain ⟨Z,n,z,e,p,q,g,i,d,_,_,_,_,a,b⟩ := tr.index eight
  have l := Nat.pow_le_pow_right z (show 105≤1+4*n by omega)
  have h := threshold (Nat.le_of_dvd z e) e
  exact ⟨Z,z,e,p,q,g,i,h.trans_le (Nat.pow_le_pow_left (l.trans a) 2),
    h.trans_le (Nat.pow_le_pow_left (l.trans b) 2),l.trans a,l.trans b⟩

#print axioms Trace.index
#print axioms Trace.bounds157
end ErdosWoods.Three.Benelux.Dividing.Nine
