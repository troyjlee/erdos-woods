import Three.BeneluxRankJump
import Three.BeneluxLiftEleven
import Three.BeneluxDividing

/-! # Independence tests for the even multiplier and a strict gap bound -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem five_independent {x y U V W N : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y=x*U) (m : y+1=(x+1)*V) (r : y+2=(x+2)*W)
    (hn : 1<N) (gap : y-x=x*(x+1)*(x+2)*(N+1))
    (good : ¬3 ∣ N ∨ Five.away N % 3 = 2 ∨
      (¬IsSquare (Five.away N) ∧ Odd (N.factorization 3)))
    {i j k l' r' a b c d e : ℕ}
    (eq : U^i*V^j*W^k*(2*N+3)^l'*N^r' = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l'=d ∧ r'=e := by
  have f : Five.Frame x y U V W N := ⟨hx,lt,same,l,m,r,hn,gap⟩
  rcases good with h|h|⟨h,t⟩
  · exact f.independent_of_not_three h eq
  · exact f.independent_of_two h eq
  exact f.independent_of_digit h (.inl t) eq

theorem dividing_gap_1155 {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ∃ s : ℕ, 1155 ≤ s ∧ 2*(y-x) = x*(x+1)*(x+2)*s := by
  obtain ⟨s,lo,eq⟩ := dividing_gap_1154 hx lt same l m r
  refine ⟨s,?_,eq⟩
  by_contra! h
  rw [show s=1154 by omega] at eq
  exact eleven_fifty_four hx lt same l m r eq

theorem lift_conditions :
  ∀ {x y s : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    x ∣ y → x+1 ∣ y+1 → x+2 ∣ y+2 → 2 < s → 2*(y-x)=x*(x+1)*(x+2)*s →
    let C := fun N d b c : ℕ => Squarefree d ∧ d ∣ N ∧
      ∃ z : ℕ, 0 < z ∧ (∀ p : ℕ, p.Prime → p ∣ z → p ∣ N) ∧
        (2*d*z^2)%(s*b*c) = 2%(s*b*c)
    ∃ a b c : ℕ, C (s+1) a b c ∧ C (s-2) b a c ∧ C (s+1) c a b ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a.Coprime c ∧ a ∣ x ∧ b ∣ x+1 ∧ c ∣ x+2 := by
  intro x y s hx lt same l m r lo eq
  obtain ⟨a,b,c,A,B,C,rest⟩ := lift_classes hx lt same l m r lo eq
  exact ⟨a,b,c,⟨A.sq,A.dvd,A.witness⟩,⟨B.sq,B.dvd,B.witness⟩,⟨C.sq,C.dvd,C.witness⟩,rest⟩

#print axioms lift_conditions
#print axioms five_independent
#print axioms dividing_gap_1155
end ErdosWoods.Three.Benelux.Shared
