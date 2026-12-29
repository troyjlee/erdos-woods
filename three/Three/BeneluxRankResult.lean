import Three.BeneluxRankSupport

/-! # Arithmetic restrictions on a dependence among the five numbers -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem five_restrictions :
  ∀ {x y U V W N : ℕ}, 1 < x → x < y →
    (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    y=x*U → y+1=(x+1)*V → y+2=(x+2)*W →
    1<N → y-x=x*(x+1)*(x+2)*(N+1) →
    let M := N / 3^(N.factorization 3)
    ∀ {i j k l r a b c d e : ℕ}, U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e →
      (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠3 ∧ q≠3 ∧ p≠q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
         p ∣ N ∧ p ∣ V ∧ ¬q ∣ N ∧ ¬q ∣ V) ∧
        3 ∣ N ∧ (IsSquare M ∨
          (9216 ∣ N ∧ 24 ∣ x+1 ∧ IsSquare V ∧
            ∃ P u v : ℕ, 2 ∣ P ∧ P%3=1 ∧ 0<u ∧ 5≤v ∧ Odd v ∧ 3*u<v ∧
              8 ∣ P^u ∧ V / 3^(V.factorization 3) = (P^u)^2 ∧ M=P^v))) := by
  intro x y U V W N hx lt same l m r hn gap M i j k t w a b c d e eq
  have f : Five.Frame x y U V W N := ⟨hx,lt,same,l,m,r,hn,gap⟩
  rcases f.split_support eq with ok|fresh
  · exact .inl ok
  rcases f.sparse_alternative eq with ok|⟨three,sq|rare⟩
  · exact .inl ok
  · exact .inr ⟨fresh,three,.inl sq⟩
  exact .inr ⟨fresh,three,.inr ⟨rare.modulus,rare.center,rare.square,rare.powers⟩⟩

#print axioms five_restrictions
end ErdosWoods.Three.Benelux.Shared
