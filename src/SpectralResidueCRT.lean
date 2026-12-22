import OrdersSweepProjection
import SelectedMetricLattice

/-!
# Simultaneous lifts of residue readings and a jet modulus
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

theorem residues (hv : Function.Injective v) (x : ∀ i, Res (v i)) :
    ∃ y : 𝓞 K, ∀ i, Res.red (v i) y = x i := by
  let J : I → Ideal (𝓞 K) := fun i => (v i).asIdeal
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    change IsCoprime (v i).asIdeal (v j).asIdeal
    refine Ideal.isCoprime_of_isMaximal fun he => hij (hv ?_)
    exact IsDedekindDomain.HeightOneSpectrum.ext he
  obtain ⟨z,hz⟩ := Ideal.quotientInfToPiQuotient_surj hc x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨y,fun i => congrFun hz i⟩

omit [Finite I] in
theorem red_nat (w : FinPlace K) : Res.red w (m:𝓞 K) = 0 ↔ w.resPrime.val ∣ m := by
  rw [Res.red_eq_zero,w.natCast_mem]

theorem jet_residues (hv : Function.Injective v)
    (hm : ∀ i, ¬ (v i).resPrime.val ∣ m)
    (x : ModO K m) (u : ∀ i, Res (v i)) :
    ∃ y : 𝓞 K, modO m y = x ∧ ∀ i, Res.red (v i) y = u i := by
  obtain ⟨a,rfl⟩ := modO_surjective x
  obtain ⟨b,hb⟩ := residues hv (fun i =>
    (Res.red (v i) (m:𝓞 K))⁻¹ * (u i - Res.red (v i) a))
  refine ⟨a + m*b,?_,fun i => ?_⟩
  · simp
  · have hn := mt (red_nat (m:=m) (v i)).mp (hm i)
    rw [map_add,map_mul,hb,←mul_assoc,mul_inv_cancel₀ hn,one_mul,add_sub_cancel]

#print axioms jet_residues

end ErdosWoods.Comparison.Orders.Auxiliary
