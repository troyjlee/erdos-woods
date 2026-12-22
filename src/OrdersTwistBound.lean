import OrdersShapingBound

/-!
# A uniform multiplication bound for all block lengths
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}

def unitCost (δ : 𝓞 K) (i : ι) : ℝ :=
  ∑ p, ∑ q, (|(β.equivFun (β p * β q) i : ℝ)| +
    |(β.equivFun (δ*β p*β q) i : ℝ)|)

def scale (δ : 𝓞 K) := ∑ i, unitCost β δ i

omit [NumberField K] in
theorem scale_nonneg (δ : 𝓞 K) : 0 ≤ scale β δ := by
  unfold scale unitCost
  positivity

omit [NumberField K] in
theorem twist_growth (δ : 𝓞 K) (hb : 0 < b) :
    Circuit.Growth β (Digit.twist (b:=b) δ) (2 * log b + scale β δ) := by
  have h := Real.log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)
  refine ⟨add_nonneg (by positivity) (scale_nonneg β δ),fun i k => ?_⟩
  unfold Circuit.weight
  refine le_trans (b := ∑ _ : Fin b × Fin b, scale β δ)
    (Finset.sum_le_sum (fun z _ => ?_)) ?_
  · refine le_trans (b := unitCost β δ k) ?_ (Finset.single_le_sum
      (f:=unitCost β δ) (fun j _ => by unfold unitCost; positivity) (Finset.mem_univ k))
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    unfold Digit.twist
    split_ifs <;> simp
    positivity
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul]
    rw [Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)

theorem calibrated_basis (K : Type) [Field K] [NumberField K] :
    ∃ (β : Basis (K →+* ℂ) ℤ (𝓞 K)) (c : ℝ), 0 ≤ c ∧ Converts β c := by
  obtain ⟨c,hc,β,hβ,_⟩ := ((Filter.eventually_ge_atTop 0).and
    (ProbeCalculus.SectorTap.sweep_basis K)).exists
  exact ⟨β,c,hc,hβ⟩

theorem summed (hm : s.height ≤ m) :
    (∑ j : s.Leaf, growth (D:=D) (b:=b) (m:=m) a j t) =
      ((2^m*a:ℕ):ℝ)*log D + Fintype.card s.Leaf*(log b+t) := by
  have hu : ∑ j : s.Leaf, rate m j = 2^m := by
    have h := s.keys_sum (k:=1) hm
    simpa [Tree.Shape.keys_eq,Batch.size_eq,rate] using h
  simp only [growth,Nat.cast_pow,Real.log_pow,Nat.cast_mul,add_assoc,Finset.sum_add_distrib]
  rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,hu,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_pow]
  simp [mul_add]

#print axioms twist_growth
#print axioms calibrated_basis
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
