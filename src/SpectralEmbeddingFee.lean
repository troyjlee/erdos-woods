import SpectralPartitionGauge
import SelectedNullKernel

/-!
# Group the window automorphisms separately at each embedding
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cascade
open scoped ComplexConjugate Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : ℚ}
    (r : Radicals t E) (σ : E →+* ℂ)
variable {D : Type} (g : D → Gal(E/ℚ)) (B : D → Band)

def rep (a : Gal(E/ℚ)) := if r.shade a then starAuto σ * a else a

theorem rep_star (a : Gal(E/ℚ)) : r.rep σ (starAuto σ * a) = r.rep σ a := by
  rw [rep,rep,r.swapped _ _ σ (starAuto_apply σ),←mul_assoc,starAuto_sq,one_mul]
  cases r.shade a <;> simp

theorem same_rep (a b : Gal(E/ℚ)) (hs : r.shade a = r.shade b) :
    r.rep σ a = r.rep σ b ↔ b = a := by
  rw [rep,rep,hs]
  cases r.shade b <;> simp [eq_comm]

theorem other_rep (a b : Gal(E/ℚ)) (hs : r.shade a ≠ r.shade b) :
    r.rep σ a = r.rep σ b ↔ b = starAuto σ * a := by
  rw [←r.rep_star σ a]
  refine r.same_rep _ _ _ ?_
  rw [r.swapped _ _ σ (starAuto_apply σ)]
  revert hs
  cases r.shade a <;> cases r.shade b <;> decide

def Separated (g : D → Gal(E/ℚ)) (B : D → Band) :=
  ∀ i j, g i = g j → ∀ w : ℝ, w ∈ B i → w ∈ B j → i = j

theorem apart_pairs (h : Separated g B) :
    Sections.Apart (r.rep σ ∘ g) (r.shade ∘ g) B :=
  fun i j e he => h i j ((r.same_rep σ _ _ he).mp e).symm

def feePair (i j : D) :=
  (if g j = g i then Axis.box directAt (B i) (B j) else 0) +
    if g j = starAuto σ * g i then Axis.box reflectAt (B i) (B j) else 0

include r in
theorem contribution (i j : D) :
    Sections.kernel (r.rep σ ∘ g) (r.shade ∘ g) B i j = feePair σ g B i j := by
  simp only [Sections.kernel,Axis.pair,Function.comp_apply,feePair]
  by_cases he : r.shade (g i) = r.shade (g j)
  · have d : g j ≠ starAuto σ * g i := by
      intro h
      rw [h,r.swapped _ _ σ (starAuto_apply σ)] at he
      exact Bool.not_ne_self _ he.symm
    simp only [ite_eq_left he,ite_eq_right d,add_zero,r.same_rep σ _ _ he]
  · have d : g j ≠ g i := fun h => he (congrArg r.shade h.symm)
    simp only [ite_eq_right he,ite_eq_right d,zero_add,r.other_rep σ _ _ he]

def evaluated (x : E) (i : D) := σ (g i x)

theorem tracked_eq (x : E) :
    Sections.tracked (r.rep σ ∘ g) (r.shade ∘ g) (fun a => σ (a x)) =
      evaluated σ g x := by
  funext i
  simp only [Sections.tracked,Axis.signal,Function.comp_apply,rep,evaluated]
  by_cases hi : r.shade (g i) = true <;> simp [hi,AlgEquiv.mul_apply,starAuto_apply]

theorem rep_norm (a : Gal(E/ℚ)) (x : E) : ‖σ (r.rep σ a x)‖ = ‖σ (a x)‖ := by
  unfold rep
  split
  · rw [AlgEquiv.mul_apply,starAuto_apply,Complex.norm_conj]
  · rfl

variable [Fintype D]

def archFee := ∑ i, ∑ j, feePair σ g B i j

include r in
theorem reference_fee (h : Separated g B) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Gauge B, Axis.price B a ≤ archFee σ g B + Axis.total B * log (2*π)/2 + ε ∧
      ∀ x : E, a.value (evaluated σ g x) = ∑ i, (B i).width * ‖σ (g i x)‖^2 := by
  obtain ⟨a,hp,hv⟩ := Sections.choose _ _ _ (r.apart_pairs σ g B h) he
  simp only [Sections.gamma,r.contribution] at hp
  refine ⟨a,hp,fun x => ?_⟩
  rw [←r.tracked_eq σ g x,hv]
  exact sum_congr rfl fun i _ => by rw [Function.comp_apply,r.rep_norm]

#print axioms reference_fee
end ErdosWoods.Comparison.Orders.Radicals
