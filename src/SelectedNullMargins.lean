import SpectralBuild

/-!
# Parameter order for a common scalar budget
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Filtration.Clip



def spanRate (C : ℕ) : ℝ := 2*C + 1

def pureRate (k a : ℕ) : ℝ := (2:ℝ)^k * ((2:ℝ)^a)^2

def excess (T δ : ℝ) (k a : ℕ) : ℝ :=
  T / ((2^k-1:ℕ):ℝ) + δ * (pureRate k a + 2)

def tailRate (T δ : ℝ) (K : ℕ) : ℝ := T/(K:ℝ)^2 + 2*δ

theorem spanRate_nonneg (C : ℕ) : 0 ≤ spanRate C := by unfold spanRate; positivity

theorem count_le (I : Type) [Fintype I] {n K : ℕ} (hK : 0 < K) :
    Design.count I n K ≤ K * Design.count I n 1 := by
  have h : 4*K+3 ≤ K*(4*1+3) := by omega
  have h' : Design.uses K ≤ K * Design.uses 1 := by unfold Design.uses; omega
  unfold Design.count
  rw [mul_left_comm K]
  apply Nat.mul_le_mul_left
  unfold Design.rawCount
  rw [mul_add]
  exact add_le_add h ((Nat.mul_le_mul_left n
    (Nat.mul_le_mul_left (2*Fintype.card I) h')).trans (le_of_eq (by ring)))

theorem cost_margins (I : Type) [Fintype I] (n C : ℕ) {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ a : ℕ, ∃ δ > 0,
      (Design.count I n K:ℝ) * spanRate C ^2 * (excess T δ k a + tailRate T δ K) ≤ ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((Design.count I n 1:ℝ) * spanRate C ^2 * T / (ε/3))
  have hK' : 0 < K := Nat.cast_pos.mp ((show 0 ≤
      (Design.count I n 1:ℝ) * spanRate C ^2 * T / (ε/3) by positivity).trans_lt hK)
  let L := (Design.count I n K:ℝ) * spanRate C ^2
  have hl : 0 ≤ L := by unfold L; positivity
  have h₁ : L * (T/(K:ℝ)^2) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h' : (Design.count I n K:ℝ) ≤ (K:ℝ) * (Design.count I n 1:ℝ) :=
      by exact_mod_cast count_le I (n:=n) hK'
    calc
      _ ≤ K * (Design.count I n 1:ℝ) * spanRate C ^2 * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (sq_nonneg _)) ht
      _ = K * ((Design.count I n 1:ℝ) * spanRate C ^2 * T) := by ring
      _ ≤ K * (K * (ε/3)) := mul_le_mul_of_nonneg_left
        ((div_lt_iff₀ (by positivity)).mp hK).le (by positivity)
      _ = _ := by ring
  obtain ⟨k,hk⟩ := exists_nat_gt (L*T/(ε/3))
  have hk' : 0 < k := Nat.cast_pos.mp ((show 0 ≤ L*T/(ε/3) by positivity).trans_lt hk)
  have hs : k ≤ 2^k-1 := by have : k < 2^k := Nat.lt_two_pow_self; omega
  have hs' : 0 < 2^k-1 := hk'.trans_le hs
  have h₂ : L * (T/((2^k-1:ℕ):ℝ)) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (ε/3)]
    exact ((div_lt_iff₀ (by positivity)).mp hk).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
  refine ⟨K,hK',k,hk',fun a => ?_⟩
  let R := L * (pureRate k a + 4)
  have hr : 0 ≤ R := by unfold R pureRate; positivity
  let δ := ε/3/(R+1)
  have hd : 0 < δ := by unfold δ; positivity
  have h₃ : δ*R ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left (show R ≤ R+1 by linarith) hd.le).trans
      (le_of_eq (div_mul_cancel₀ _ (by positivity)))
  refine ⟨δ,hd,?_⟩
  change L * (excess T δ k a + tailRate T δ K) ≤ ε
  unfold excess tailRate
  unfold R at h₃
  linear_combination h₁ + h₂ + h₃

#print axioms cost_margins
end ErdosWoods.Comparison.Orders.Null
