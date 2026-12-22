import SpectralCompanionRows

/-!
# The full and companion rates can be made simultaneously small

Choose the depth of the marked branch first, then the number K
of sink steps. The indicator surcharge has already been divided by
K. The companion row cost has a full factor K squared below it.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical
variable {I X : Type} [Fintype I]
  {W : (X → ℕ) → ℝ} {T δ : ℝ} {c : I → X → ℕ} {core : Set X}
  {M k a l b m Z K d C : ℕ}

open Filtration.Clip

private theorem trim_cost {A B ε : ℝ} {K : ℕ}
    (hK : 0 < K) (hx : A ≤ K * B) {x : ℝ}
    (hx' : B * x ≤ ε) (hh : 0 ≤ x) :
    A * (x / K) ≤ ε := by
  calc
    _ ≤ K * B * (x / K) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = B * x := by field_simp
    _ ≤ _ := hx'

theorem joint_margins (I : Type) [Fintype I] (n C : ℕ) {ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ a : ℕ, ∃ δ > 0,
      (Design.count I n K:ℝ) * spanRate C ^2 * (mainRate T δ K k a + auxRate T δ K k a) ≤ ε := by
  let B := (Design.count I n 1:ℝ) * spanRate C ^2
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (B*T/(ε/3))
  have hk' : 0 < k := Nat.cast_pos.mp ((by positivity : 0 ≤ B*T/(ε/3)).trans_lt hk)
  have hs : k ≤ 2^k-1 := by have : k < 2^k := Nat.lt_two_pow_self; omega
  have hs' : 0 < 2^k-1 := hk'.trans_le hs
  have h₁ : B * (T/((2^k-1:ℕ):ℝ)) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ε/3)]
    exact ((div_lt_iff₀ (by positivity)).mp hk).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
  let R := ((2:ℝ)^(k+1)*4+3)*T
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (B*R/(ε/3))
  have hK' : 0 < K := Nat.cast_pos.mp ((by positivity : 0 ≤ B*R/(ε/3)).trans_lt hK)
  let L := (Design.count I n K:ℝ)*spanRate C ^2
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : L ≤ K * B := by
    unfold L B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_le I (n:=n) hK') (sq_nonneg _)
  have h₂ : B * (R/(K:ℝ)) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ε/3)]
    exact ((div_lt_iff₀ (by positivity)).mp hK).le
  have ht₁ := trim_cost hK' hc h₁ (by positivity)
  have ht₂ := trim_cost hK' hc h₂ (by positivity)
  rw [show R / (K:ℝ) / K = R / (K:ℝ)^2 by field_simp] at ht₂
  refine ⟨K,hK',k,hk',fun a => ?_⟩
  let H := L * (4*(pureRate k a + 2))
  have hH : 0 ≤ H := by unfold H pureRate; positivity
  let δ := ε/3/(H+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₃ : δ*H ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left (show H ≤ H+1 by linarith) hδ.le).trans
      (le_of_eq (div_mul_cancel₀ _ (by positivity)))
  refine ⟨δ,hδ,?_⟩
  unfold mainRate auxRate
  unfold H at h₃
  unfold R at ht₂
  unfold L at h₃ ht₁ ht₂
  linarith only [ht₁,ht₂,h₃]

#print axioms joint_margins
end ErdosWoods.Comparison.Orders.Null
