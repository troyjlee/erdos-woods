import SelectedCascadeCompound
import SelectedCascadeSafe
/-! Valuation constraints for the original observation leg and its quadratic correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)


structure Secure (U : Subring R) (f : F →+* R) (z : Port P n → R) : Prop where
  fixed (a) : f a ∈ U
  marks (d k) : mark (z ∘ some) d k ∈ U
  slots (d t) : sig (z ∘ some) d t ∈ U
  debt (d t) : (1-z none) * sig (z ∘ some) d t ∈ U
  double (d t) : (1-z none) * ((1-z none) * sig (z ∘ some) d t) ∈ U

namespace Secure
variable {U : Subring R} {f z} (h : Secure U f z)

include h
omit [IsAlgClosed F] in
theorem polynomial (p : MvPolynomial (Point Δ N) (localRing v)) :
    eval₂Hom (f.comp (put v F)) (pins Δ z) p ∈ U := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact h.fixed _
  | add _ _ hr hs => rw [map_add]; exact add_mem hr hs
  | mul_X _ i hr =>
    rw [map_mul,eval₂Hom_X']; exact mul_mem hr (h.slots _ _)

theorem safe (x : P.Assign n) (d : Δ) :
    A₀.input e u f z x d ∈ U := by
  unfold input matrix
  apply Kit.output_mem
  · exact fun _ => h.polynomial _
  · exact fun _ => h.slots _ _
  · exact fun _ => h.debt _ _
  · exact fun _ => h.fixed _
  · exact fun _ => h.fixed _
  · exact fun _ => h.double _ _

omit [NumberField K] in
theorem still (x : P.Assign n) d : idle e f z d x ∈ U :=
  U.sum_mem fun _ _ => mul_mem (h.slots _ _) (h.fixed _)

omit [IsAlgClosed F] in
theorem curvature (d j : Δ) : A₀.twist f z d j ∈ U := by
  unfold twist matrix Kit.hessian
  rw [Matrix.of_apply,mul_left_comm (1-z none)]
  refine mul_mem (mul_mem (mul_mem (h.polynomial _) (h.debt _ _))
    (h.polynomial _)) (mul_mem (h.polynomial _) (h.slots _ _))

end Secure

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Finite X] [Fintype J] [Fintype D] {e} (S : Gauss.System e)
  {w : Port P n → ℝ}

structure Allows (w : Port P n → ℝ) : Prop where
  debt : w none ≤ 0
  signal : ∀ d t, 0 ≤ w (some (.inl ⟨d,t⟩)) + 2*w none
  mark : ∀ d k, 0 ≤ w (some (.inr ⟨d,k⟩))

omit [CharZero F] [IsAlgClosed F] [Finite X] [Fintype J] in
theorem secure (h : Allows w) : Secure S.cold.int S.arena.emb (S.arena.x w) := by
  have hv := h.debt
  have h' := S.generic_cold.av_x w
  have hw (d t) := h.signal d t
  have hd : S.cold.av (1-S.arena.x w none) ≤ exp (-w none) := by
    rw [sub_eq_add_neg]
    exact (S.cold.ultra ..).trans (max_le
      (by rw [map_one,one_le_exp_iff]; exact neg_nonneg.mpr hv)
      (by rw [S.cold.av.map_neg,h']))
  refine ⟨fun a => ?_, fun d k => ?_,fun d t => ?_,fun d t => ?_,fun d t => ?_⟩
  · rw [PriceAt.mem_int,S.cold_emb]
    exact trivAV_le_one _
  · unfold mark
    split
    · exact one_mem _
    rw [PriceAt.mem_int,Function.comp_apply,h',exp_le_one_iff,neg_nonpos]
    exact h.mark d k
  · rw [PriceAt.mem_int,sig,Function.comp_apply,h',exp_le_one_iff,neg_nonpos]
    linarith only [hw d t,hv]

  · rw [PriceAt.mem_int,map_mul,sig,Function.comp_apply,h']
    apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans
    rw [←exp_add,exp_le_one_iff]
    linarith only [hw d t,hv]
  · rw [PriceAt.mem_int,map_mul,map_mul,sig,Function.comp_apply,h']
    apply (mul_le_mul hd (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
      (mul_nonneg (S.cold.av.nonneg _) (exp_pos _).le) (exp_pos _).le).trans
    rw [←exp_add,←exp_add,exp_le_one_iff]
    linarith only [hw d t]

#print axioms secure
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
