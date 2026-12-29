import Three.BeneluxReverseSlope

/-! Quantitative bounds on the endpoint residue and its scale. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

private theorem coefficients {X A N D : ℕ} {s : ℤ}
    (hx : 999 ≤ X) (hs : s=1 ∨ s = -1)
    (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (8+(D:ℤ))*N = 4*((A:ℤ)+3*s*X+2)^2) :
    99*X^2 ≤ 100*N ∧ D*N ≤ 4*A^2 + 25*A*X + 29*X^2 := by
  have ha : (0:ℤ) ≤ A := by omega
  zify at hx ⊢
  have sq := mul_le_mul_of_nonneg_right hx (show 0 ≤ (X:ℤ) by omega)
  have mix := mul_le_mul_of_nonneg_left hx ha
  rcases hs with rfl|rfl <;> constructor <;> nlinarith only [ha,hx,sq,mix,hm,hn]

theorem combined_cost {X Y A G L N K u : ℕ} (hx : 0 < X)
    (x : X=G*u) (ea : X^3=Y*A) (pair : K*N ≤ L^2)
    (prod : L*G < 2*Y) :
    K*N*A^2 ≤ 4*u^2*X^4 := by
  have h : L*X*A ≤ 2*u*X^3 := by
    calc
      _ = L*G*(u*A) := by rw [x]; ring
      _ ≤ 2*Y*(u*A) := Nat.mul_le_mul_right _ prod.le
      _ = _ := by rw [ea]; ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx (n:=2))
  nlinarith only [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right (A^2*X^2) pair]

theorem bounds {X A N u r K : ℕ} {s : ℤ}
    (hx : 999 ≤ X) (hs : s=1 ∨ s = -1)
    (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (8+(r:ℤ)*u^2)*N = 4*((A:ℤ)+3*s*X+2)^2)
    (cost : K*N*A^2 ≤ 4*u^2*X^4) (hk : 6 ≤ K)
    (pos : 0 < r) (big : 20 ≤ r*K) :
    u ≤ 80 ∧ r*u^2 ≤ 5*u^2+27*u+40 := by
  obtain ⟨lo,hi⟩ := coefficients (D:=r*u^2) hx hs hn (by simpa using hm)
  have px : 0 < X := by omega
  have h₀ := Nat.mul_le_mul_right (A^2) lo
  have h₁ : 495*A^2 ≤ 100*(r*u^2)*X^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos px (n:=2))
    nlinarith only [Nat.mul_le_mul_right (N*A^2) big, Nat.mul_le_mul_left r cost,h₀]
  have h₂ : A ≤ u*X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos px (n:=2))
    nlinarith only [Nat.mul_le_mul_right (N*A^2) hk, cost,h₀,Nat.zero_le (u^2*X^4)]
  have h₃ := Nat.mul_le_mul_left (r*u^2) lo
  have h₄ : A ≤ 30*X := by
    by_contra! bad
    nlinarith only [h₁,h₃,hi, Nat.mul_lt_mul_of_pos_right bad px,
      Nat.mul_le_mul_left A bad.le,Nat.pow_pos px (n:=2)]
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos px (n:=2))
    nlinarith only [h₃,hi, Nat.mul_le_mul_right (u^2*X^2) pos,
      Nat.pow_le_pow_left h₄ 2, Nat.mul_le_mul_right X h₄, Nat.zero_le (X^2)]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos px (n:=2))
    nlinarith only [h₃,hi,Nat.pow_le_pow_left h₂ 2, Nat.mul_le_mul_right X h₂,
      Nat.zero_le (u^2*X^2), Nat.zero_le (u*X^2), Nat.zero_le (X^2)]

#print axioms bounds
end ErdosWoods.Three.Benelux.Reverse.Edge
