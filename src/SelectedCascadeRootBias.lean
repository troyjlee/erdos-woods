import SelectedCascadeIdle
/-! Account for the duplicated root at the zero symbol of a finite seed alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Noise
open Filter Topology
open scoped Seed

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (τ : F →+* ℂ)


def bias (q k : ℕ) : ℝ := if q-1 ∣ k then 1 else (q:ℝ)⁻¹

private theorem root_average {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (q-1))
    (hq : 1 < q) (k : ℕ) :
    (𝔼 j : Fin q, (z ^ (j.val-1)) ^ k) = bias q k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_sub_one] at hz
  by_cases hm : m ∣ k
  · have ht (i : ℕ) : (z ^ i) ^ k = 1 := by
      rw [pow_right_comm, (hz.pow_eq_one_iff_dvd k).mpr hm, one_pow]
    simp [ht,bias,hm]
  have he : ∑ i ∈ range m, (z ^ k) ^ i = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd k).mp hm))
    rw [geom_sum_mul, pow_right_comm,hz.pow_eq_one,one_pow, sub_self,zero_mul]
  rw [expect_eq_sum_div_card, card_univ,Fintype.card_fin,Fin.sum_univ_succ]
  rw [←Fin.sum_univ_eq_sum_range] at he
  simp [bias,hm,pow_right_comm z _ k,he,one_div]

local instance (b : ℝ) : Fintype (Seed.Index b) := Fintype.ofFinite _

def drift (b : ℝ) (k : ℕ) :=
  ∏ p : Seed.Index b, bias (Seed.q p.val (Seed.cutoff b)) k

theorem embedded (b : ℝ) [s : Fintype (Seed b)] (k : ℕ) :
    (𝔼 x : Seed b, τ (Seed.value F x)^k) = drift b k := by
  let inst := (inferInstance : Fintype (∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))))
  rw [Subsingleton.elim s (show Fintype (Seed b) from inst)]
  change (𝔼 x : (∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))),
    τ (Seed.value F x)^k) = _
  let t (p : Seed.Index b) (z : Fin (Seed.q p.val (Seed.cutoff b))) :=
    τ (Seed.slot F (p:=p.val) (n:=Seed.cutoff b) z)^k
  refine Eq.trans (b := 𝔼 x : (∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))), ∏ p, t p (x p)) ?_ ?_
  · refine expect_congr rfl fun x _ => ?_
    rw [Seed.value_eq F x,map_prod,←prod_pow]
  simp only [drift,Complex.ofReal_prod]
  simp_rw [expect_eq_sum_div_card,card_univ]
  simp only [Fintype.card_pi]
  rw [←Fintype.prod_sum t,Nat.cast_prod,←prod_div_distrib]
  apply prod_congr rfl
  intro p _
  rw [←card_univ,← expect_eq_sum_div_card]
  simpa [t,Seed.slot] using root_average ((Seed.root_isPrimitiveRoot F p.val
    (Seed.cutoff b)).map_of_injective τ.injective) (Seed.one_lt_q ..) k

#print axioms embedded
end Noise
end ErdosWoods.Comparison.Orders.Cascade
