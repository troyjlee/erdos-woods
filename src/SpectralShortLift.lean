import SpectralResidueCRT

/-!
# Simultaneous jet and residue lifts of controlled size
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary
open NumberField Finset Real Filter
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Finite I]
  {v : I → FinPlace K} {m n : ℕ}

open Width

def overhead (K : Type) [Field K] [NumberField K] :=
  log (1 + ∑ σ : K →+* ℂ, Metric.radius σ)

theorem overhead_nonneg : 0 ≤ overhead K := by
  apply log_nonneg
  unfold Metric.radius
  exact le_add_of_nonneg_right (by positivity)

theorem overhead_bound (σ : K →+* ℂ) : Metric.radius σ ≤ exp (overhead K) := by
  have hp (τ : K →+* ℂ) : 0 ≤ Metric.radius τ := by unfold Metric.radius; positivity
  have he : 0 ≤ ∑ τ : K →+* ℂ, Metric.radius τ := sum_nonneg fun τ _ => hp τ
  rw [overhead,exp_log (by positivity)]
  exact (single_le_sum (s:=univ) (fun τ _ => hp τ) (mem_univ σ)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem short_modulo (h : 0 < n) (x : 𝓞 K) :
    ∃ b : 𝓞 K, ∀ σ : K →+* ℂ,
      ‖σ ((x - n*b:𝓞 K):K)‖ ≤ (n:ℝ) * exp (overhead K) := by
  obtain ⟨b,hb⟩ := Metric.round (fun σ : K →+* ℂ => σ (x:K) / (n:ℂ))
    (fun σ => by simp [ComplexEmbedding.conjugate])
  refine ⟨b,fun σ => ?_⟩
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have he : σ ((x - n*b:𝓞 K):K) = -(n:ℂ) * (σ (b:K) - σ (x:K)/(n:ℂ)) := by
    simp only [map_sub,map_mul,map_natCast]
    field_simp
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((hb σ).trans (overhead_bound σ)) (by positivity)

theorem short_lift (hv : Function.Injective v) (hm : 0 < m) (hn : 0 < n)
    (ha : ∀ i, ¬ (v i).resPrime.val ∣ m) (hb : ∀ i, (v i).resPrime.val ∣ n)
    (x : ModO K m × (∀ i, Res (v i))) :
    ∃ y : 𝓞 K, modO m y = x.1 ∧ (∀ i, Res.red (v i) y = x.2 i) ∧
      ∀ σ : K →+* ℂ, ‖σ (y:K)‖ ≤ exp (log m + log n + overhead K) := by
  obtain ⟨a,ha',he⟩ := jet_residues hv ha x.1 x.2
  obtain ⟨b,hb'⟩ := short_modulo (Nat.mul_pos hm hn) a
  refine ⟨a - ↑(m*n)*b,?_,?_,?_⟩
  · simp [ha']
  · intro i
    rw [Nat.cast_mul,map_sub,map_mul,map_mul,(red_nat _).mpr (hb i),mul_zero,
      zero_mul,sub_zero,he]
  · intro σ
    rw [exp_add,exp_add,exp_log (by positivity),exp_log (by positivity),←Nat.cast_mul]
    exact hb' σ

#print axioms short_lift

end ErdosWoods.Comparison.Orders.Auxiliary
