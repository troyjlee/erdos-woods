import SelectedCascadePolynomial

/-!
# Passing two-state comparisons through upper bounds and limits
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Fintype X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}
open Topology
namespace Shift.Formula

variable {d : Shift K ν} {V : Finset (FinPlace K)}
    {f F : Profile S ν} {M g G : (K →+* ℂ) → ℝ} {c C : ℝ}

theorem transfer (hs : Core S) {n : ℝ} (hn : 0 < n)
    (h : d.Formula S V (fun σ => n * M σ) F G C)
    (hF : Bounded S F) (hf : Bounded S f)
    (h₀ : ∀ p, Good S.arena p → ∀ w, F p w - C ≤ n * (f p w - c))
    (h₁ : ∀ σ, G σ - C ≤ n * (g σ - c)) : d.Formula S V M f g c := by
  unfold Formula at *
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ (h.trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [mul_left_comm,← Mean.mul]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    refine Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
      ((Mean.Bdd.const _).sub (hF _ _ _)) ?_
    intro u
    linarith only [h₀ _ (hs.good u) d.w]
  rw [mul_expect]
  refine expect_le_expect fun σ _ => ?_
  unfold gain
  linarith only [h₁ σ,mul_le_mul_of_nonneg_left (h₀ _ hs.cold_good (d.second σ)) d.hq]

theorem limit {I : Type} (l : Filter I) [l.NeBot]
    {B : I → (K →+* ℂ) → ℝ} {H : I → Profile S ν} {J : I → (K →+* ℂ) → ℝ}
    {b : I → ℝ}
    (hB : ∀ σ, Tendsto (fun j => B j σ) l (𝓝 (M σ)))
    (hJ : ∀ σ, Tendsto (fun j => J j σ) l (𝓝 (g σ)))
    (hH : ∀ w, Tendsto (fun j => H j S.cold w) l (𝓝 (f S.cold w)))
    (hv : ∀ v, Tendsto (fun j => S.mean v d.t (fun u => H j (S.lab u) d.w)) l
      (𝓝 (S.mean v d.t (fun u => f (S.lab u) d.w))))
    (hb : Tendsto b l (𝓝 c))
    (h : ∀ᶠ j in l, d.Formula S V (B j) (H j) (J j) (b j)) :
    d.Formula S V M f g c := by
  simp only [Formula,gain,Mean.sub,Mean.const,Finset.expect] at *
  apply le_of_tendsto_of_tendsto _ _ h
  · exact tendsto_finsetSum _ fun v _ => (hb.sub (hv v)).const_mul _
  exact (tendsto_finsetSum _ fun σ _ => ((hB σ).const_mul _).add
    (((hJ σ).sub hb).add (((hH _).sub hb).const_mul _))).const_smul _

theorem epsilon (B : ℝ → (K →+* ℂ) → ℝ)
    (hB : ∀ σ, Tendsto (fun j => B j σ) (𝓝[>] 0) (𝓝 (M σ)))
    (h : ∀ ε, 0 < ε → d.Formula S V (B ε) f g (c-ε)) :
    d.Formula S V M f g c := by
  refine limit (𝓝[>] 0) (H:=fun _ => f) (J:=fun _ => g) (b:=fun ε => c-ε)
    hB (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) ?_ (eventually_nhdsWithin_of_forall h)
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using h0.const_sub c

end Shift.Formula
end ErdosWoods.Comparison.Orders.Cascade
