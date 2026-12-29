import Three.BeneluxReverseReduction
import Three.BeneluxReverseNeighbors

/-!
# A cubic at either endpoint is incompatible with three reverse squares

These two statements only use equality of supports at the two
neighboring positions. The sign of s handles the two orientations.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

theorem no_cube {X Y U V W Z : ℕ} {s : ℤ} (hs : s=1 ∨ s = -1)
    (hu : (U:ℤ)=X+s) (hv : (V:ℤ)=Y+s)
    (hw : (W:ℤ)=X+2*s) (hz : (Z:ℤ)=Y+2*s)
    (high : 999 ≤ X) (lt : X < Y)
    (su : U.primeFactors = V.primeFactors) (sw : W.primeFactors = Z.primeFactors)
    (ru : U ∣ V^2) (rw : W ∣ Z^2) (rx : X ∣ Y^2)
    (prod : U.gcd V * W.gcd Z * X.gcd Y < 2*Y) : ¬Y ∣ X^3 := by
  rintro ⟨A,eq⟩
  obtain ⟨M,p,q,hm,hp,hq,ne,dv,cost⟩ :=
    neighbors hs hu hv hw hz eq (by omega) (by omega) lt su sw ru rw
  have hn : ((U*W:ℕ):ℤ) = (X+s)*(X+2*s) := by rw [Nat.cast_mul,hu,hw]
  exact exclusion high hs rx eq hn hm hp hq ne dv cost prod

theorem left {x y : ℕ} (high : 999 ≤ x) (lt : x < y)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬ y ∣ x^3 := by
  have prod := product (by omega : 0 < x) lt
  rw [mul_assoc,mul_comm] at prod
  exact no_cube (s:=1) (.inl rfl) (by omega) (by omega) (by omega) (by omega)
    high lt s₁ s₂ r₁ r₂ r₀ prod

theorem right {x y : ℕ} (high : 999 ≤ x+2) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬ y+2 ∣ (x+2)^3 := by
  have prod := product (by omega : 0 < x) lt
  rw [mul_comm (x.gcd y)] at prod
  exact no_cube (s:=-1) (.inr rfl) (by omega) (by omega) (by omega) (by omega)
    high (by omega) s₁ s₀ r₁ r₀ r₂ (prod.trans_le (by omega))

#print axioms left
#print axioms right
end ErdosWoods.Three.Benelux.Reverse.Edge
