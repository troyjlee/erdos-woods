import Match.ConcentrationHeights

/-!
# Recovering all the candidates for a concentrated excess

Both indices in the conclusion depend only on the smaller center,
the designated prime, and the permitted part outside it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000
namespace ErdosWoods.Three
open Benelux Benelux.Concentration SinglePrime

namespace SinglePrime
variable {X C C' f p B : ℕ}

private theorem increase (a : admissible X C) (l : C≤C') : admissible X C' := by
  refine ⟨a.1.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)),?_⟩
  rcases a.2 with h|h
  · exact .inl (h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))
  · exact .inr (h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))

theorem indices (X f : ℕ) (pr : p.Prime) (bp : 0<B) :
    ∃ i j : ℕ, IsLeast {k : ℕ | admissible X (2^f*p^k)} i ∧
      IsLeast {k : ℕ | 2^155*X^3 < (B*p^k)^5} j := by
  classical
  have gt (u : ℕ) : u < p^u := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left pr.two_le u)
  have left : ∃ i, admissible X (2^f*p^i) := by
    let C := X^8+X+1
    have c : X^8<C := by unfold C;omega
    have large : X<C := by unfold C;omega
    have small : C≤2^f*p^C := (gt C).le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    refine ⟨C,increase ?_ small⟩
    have cp : 0<C := by omega
    exact ⟨c.trans_le ((Nat.le_self_pow (by decide : 13≠0) C).trans
        (Nat.le_mul_of_pos_left _ (by positivity))),
      Or.inl (large.trans_le ((Nat.le_self_pow (by decide : 2≠0) C).trans
        (Nat.le_mul_of_pos_left _ (by positivity))))⟩
  have right : ∃ j, 2^155*X^3 < (B*p^j)^5 := by
    let t := 2^155*X^3
    exact ⟨t,(gt t).trans_le ((Nat.le_mul_of_pos_left _ bp).trans
      (Nat.le_self_pow (by decide : 5≠0) _))⟩
  exact ⟨Nat.find left,Nat.find right,⟨Nat.find_spec left,fun _ h => Nat.find_min' left h⟩,
    ⟨Nat.find_spec right,fun _ h => Nat.find_min' right h⟩⟩

theorem index_le {x y i : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (first : IsLeast {k : ℕ | admissible (x+1) (2^f*p^k)} i)
    (part : tenExcess (x+1) (y+1) ≤ 2^f*value (x,y) p) :
    i≤(tenExcess (x+1) (y+1)).factorization p := by
  obtain ⟨large,h⟩ := match_high_mass lt same div
  exact first.2 (increase ⟨large,h.imp_right And.left⟩ part)

end SinglePrime

theorem match_concentration_candidates {x p f : ℕ} (pr : p.Prime) (dx : p∣x+1)
    (big : 2^(490+5*f)≤x+1 ∨ 2^(56+f)≤p^(9*(x+1).factorization p)) :
    let X := x+1
    let B := p^(9*X.factorization p)
    ∃ i j : ℕ, IsLeast {k : ℕ | admissible X (2^f*p^k)} i ∧
      IsLeast {k : ℕ | 2^155*X^3 < (B*p^k)^5} j ∧
      ∀ y : ℕ, x<y → (∀ l<3, (x+l).primeFactors=(y+l).primeFactors) →
        (∀ l<3, x+l∣y+l) → 10*X.factorization p≤(y+1).factorization p →
        let E := tenExcess X (y+1)
        E≤2^f*p^(E.factorization p) →
        let candidate := fun k => x + x*X*(x+2)*residue X p k/2
        y=candidate i ∨ (X<2^(5720+55*f) ∧ B<2^(110+f) ∧ y=candidate j) := by
  intro X B
  have xp : 0<X := by unfold X;omega
  have pp := pr.pos
  have bp : 2^9≤B := (Nat.pow_le_pow_left pr.two_le 9).trans
    (Nat.pow_le_pow_right pp (by have := pr.factorization_pos_of_dvd xp.ne' dx;omega))
  obtain ⟨i,j,first,last⟩ := indices X f pr (by omega : 0<B)
  refine ⟨i,j,first,last,?_⟩
  intro y lt same div sel E part candidate
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  let D := p^(E.factorization p)
  have ik : i≤E.factorization p := index_le lt same div first part
  obtain ⟨s,V,A,gap⟩ := frame lt same div pr ((highPart_prime_iff xp pr).mpr ⟨dx,sel⟩)
  obtain ⟨_,u,w⟩ := heights lt same div gap
  have sp : 0<s := by have := A.low;omega
  have tight : Real.log s ≤ 0.332993*Real.log X + 32*Real.log 2 + 0.10166*Real.log E :=
    by simpa only [X,E,Nat.cast_succ] using u
  have upper : Real.log s ≤ 0.596992*Real.log X + 31*Real.log 2 :=
    by simpa only [X,Nat.cast_succ] using w
  have get (k : ℕ) (ke : k≤E.factorization p) (h : s<B*p^k) : y=candidate k := by
    have r : s=residue X p k := recover pr xp yp A.value dx A.low.le A.gap sel ke
      (by rw [pow_add];exact h)
    unfold candidate X
    unfold X at r
    rw [←r,←gap]
    omega
  rcases le_or_gt (2^(5720+55*f)) X with high|below
  · exact .inl (get i ik (full_size xp bp sp pr first.1 upper (.inl high)))
  rcases le_or_gt (2^(110+f)) B with high|short
  · exact .inl (get i ik (full_size xp bp sp pr first.1 upper (.inr high)))
  rcases le_or_gt ((B*D)^5) (2^155*X^3) with small|large
  · exact .inl (get i ik (split_size xp bp sp pr first.1 ep (by positivity : 0<D)
      part small tight big))
  have jk : j≤E.factorization p := last.2 large
  have tp : 0<B*p^j := Nat.mul_pos (by omega) (by positivity)
  exact .inr ⟨below,short,get j jk (second_size xp sp tp last.1 upper)⟩

#print axioms match_concentration_candidates
end ErdosWoods.Three
