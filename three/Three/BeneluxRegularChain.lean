import Three.BeneluxRegularMove
import Three.BeneluxOrbitSign

/-! # The two starting values of a regular parameter chain

The standard alternation on the squares is a matrix of determinant one
and trace t²+2. Its last coordinate always starts at one. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular
open Vieta

def pair (t a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,1)
  | n+1 =>
    let (r,s) := pair t a n
    (r+t*(s+t*r),s+t*r)

theorem pair_step (t a k : ℕ) :
    pair t a (k+1) = ((pair t a k).1+t*((pair t a k).2+t*(pair t a k).1),
      (pair t a k).2+t*(pair t a k).1) := by rw [pair]

theorem reduce {m n t : ℕ} (mp : 0<m) (np : 0<n) (ht : 0<t) (co : m.Coprime n)
    (eq : m^2+t=n^2+t*m*n) :
    ∃ a k, (a=1 ∨ a+1=t) ∧ pair t a k = (m,n) := by
  by_cases h : n=1
  · subst n
    exact ⟨m,0,terminal mp eq,rfl⟩
  obtain ⟨r,s,f,g,rp,sp,c,e⟩ := move (by omega) ht co eq
  have sn : s<n := by
    have : 0<t*r := by positivity
    omega
  obtain ⟨a,k,d,p⟩ := reduce rp sp ht c e
  exact ⟨a,k+1,d,by rw [pair_step,p];simp only;rw [←g,←f]⟩
termination_by n

theorem pair_formula (t a k : ℕ) :
    let z := (t:ℤ)^2
    ((pair t a k).2:ℤ) = U z (k+1) + ((t:ℤ)*a-z-1)*U z k ∧
    ((pair t a k).1:ℤ) = a*U z (k+1) + ((t:ℤ)-a)*U z k := by
  dsimp only
  induction k with
  | zero => simp [pair,U]
  | succ k ih =>
    rw [pair_step]
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [ih.1,ih.2,U.eq_3]
    constructor <;> ring

private theorem no_negative_square {L r : ℤ} (p : 3≤L) (h : L%4=3)
    (sq : r^2 ≡ -1 [ZMOD L]) : False := by
  lift L to ℕ using (by omega)
  have a := jacobiSym.mod_left' sq
  rw [jacobiSym.pow_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega),ite_eq_right (by omega)] at a
  exact absurd a (ne_of_gt (by nlinarith [sq_nonneg (jacobiSym r L)]))

theorem index_odd {t a k S : ℕ} (odd : t%2=1) (pos : 0<k)
    (sq : (pair t a k).2=S^2) : k%2=1 := by
  by_contra h
  let z := (t:ℤ)^2
  have tp : (0:ℤ)<t := by omega
  have zp : 0<z := by unfold z; positivity
  have o : z%2=1 := by
    have l : (t:ℤ) ≡ 1 [ZMOD 2] := by rw [Int.ModEq];omega
    exact (l.pow 2).trans (by decide : (1:ℤ)^2 ≡ 1 [ZMOD 2])
  obtain ⟨L,hp,hl,p,q⟩ : ∃ L : ℤ, 3≤L ∧ L%4=3 ∧
      U z k ≡ 0 [ZMOD L] ∧ U z (k+1) ≡ -1 [ZMOD L] := by
    by_cases f : 4∣k
    · obtain ⟨L,b,c,_,p,q⟩ := trace_witness zp o pos f
      exact ⟨L,b,by omega,p,q⟩
    obtain ⟨b,hb⟩ : ∃ b, k=2*1*(2*b+1) := ⟨k/4,by omega⟩
    have z4 : z%4=1 := by
      rcases (show (t:ℤ) ≡ 1 [ZMOD 4] ∨ (t:ℤ) ≡ 3 [ZMOD 4] by
        simp only [Int.ModEq];omega) with u|u
      · exact (u.pow 2).trans (by decide : (1:ℤ)^2 ≡ 1 [ZMOD 4])
      exact (u.pow 2).trans (by decide : (3:ℤ)^2 ≡ 1 [ZMOD 4])
    have id : traceU z 1 = z+2 := by simp [traceU,U]; ring
    exact ⟨traceU z 1,by rw [id];omega,by rw [id];omega,by rw [hb];exact trace_odd_shift z 1 b⟩
  apply no_negative_square (r:=S) hp hl
  rw [←Nat.cast_pow,←sq,(pair_formula t a k).1]
  simpa using q.add (p.mul_left ((t:ℤ)*a-z-1))

#print axioms reduce
#print axioms index_odd
end ErdosWoods.Three.Benelux.Regular
