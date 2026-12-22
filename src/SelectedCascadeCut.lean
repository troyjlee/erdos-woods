import SelectedCascadeAmounts

/-!
# Tensor cuts with an integral multiple

D is fixed before taking powers. The global factor n amplifies
the gap between the chosen and discarded Newton coefficients.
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
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}

structure Cut (S : Gauss.System i) (L : Layout Plane X) (n D : ℕ) (d C : ℝ) where
  main : X → A
  low : InfinitePlace K → X → A
  integral : ∀ x, IsIntegral ℤ (main x)
  clear : ∀ j x, IsIntegral ℤ ((D:A)^n * low j x)
  exact_price : amt S S.cold L main = ↑C
  gap : ∀ j, amt S S.cold L (low j) ≤ ↑(C-d)

namespace Cut
variable {n D : ℕ} {d C : ℝ} (F : Cut S L n D d C)

def amend (M : ℕ) (c : InfinitePlace K → 𝓞 K) (j : InfinitePlace K) : X → A :=
  (i ((c j):K) * ((M*D:ℕ):A)^n) • F.low j

def fixed (N M : ℕ) (c : InfinitePlace K → 𝓞 K) : X → A :=
  corrected i N (M*D) n c F.main F.low

def term (c : InfinitePlace K → 𝓞 K) (j : InfinitePlace K) : X → A :=
  (i ((c j):K) * (D:A)^n) • F.low j

theorem term_integral (c : InfinitePlace K → 𝓞 K) (j : InfinitePlace K) (x : X) :
    IsIntegral ℤ (F.term c j x) := by
  have hz : IsIntegral ℤ (i (c j : K)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) i (by ext; simp) (c j).property
  simpa only [term,Pi.smul_apply,smul_eq_mul,mul_assoc] using
    hz.mul (F.clear j x)

theorem amend_eq (M : ℕ) (c : InfinitePlace K → 𝓞 K) (j : InfinitePlace K) :
    F.amend M c j = i ((M:K)^n) • F.term c j := by
  ext; simp [amend,term,mul_pow];ring

theorem fixed_integral (N M : ℕ) (c : InfinitePlace K → 𝓞 K) (x : X) :
    IsIntegral ℤ (F.fixed N M c x) := by
  change IsIntegral ℤ ((N:A)*F.main x - (∑ j, F.amend M c j) x)
  rw [Finset.sum_apply]
  refine ((isIntegral_natCast N).mul (F.integral x)).sub (IsIntegral.sum _ fun j _ => ?_)
  rw [amend_eq,Pi.smul_apply,map_pow,map_natCast]
  exact ((isIntegral_natCast M).pow n).mul (F.term_integral c j x)

theorem term_gap (c : InfinitePlace K → 𝓞 K) (j : InfinitePlace K) :
    amt S S.cold L (F.term c j) ≤ ↑(C-d) :=
  (cold_smul_le _).trans (F.gap j)

theorem fixed_cold (hs : s.Nonempty) (hL : L.supp ⊆ s) {N : ℕ} (hN : 0 < N)
    (M : ℕ) (c : InfinitePlace K → 𝓞 K)
    (hg : Flat.width s * log (Fintype.card (InfinitePlace K)) + Flat.width s * log 2 < d) :
    ↑(C-Flat.width s * log 2) ≤ amt S S.cold L (F.fixed N M c) := by
  have hn : (N:A) ≠ 0 := by
    rw [← map_natCast i N]
    exact (map_ne_zero_iff i i.injective).mpr (by exact_mod_cast hN.ne')
  exact amt_survive hs hL ((cold_smul hn).trans F.exact_price)
    (amt_sum hs hL (fun j => (cold_smul_le _).trans (F.gap j))) (by linarith)

theorem fixed_hot (hs : s.Nonempty) (hL : L.supp ⊆ s) {N M : ℕ} (hN : 0 < N)
    (hM : 0 < M) (c : InfinitePlace K → 𝓞 K) (hc : Core S)
    {v t} (u : S.Ω v t) (ht : 0 < t) {g : ℝ}
    (h1 : amt S (S.lab u) L F.main ≤ ↑(C-g))
    (h2 : t * n * log (v.abv (M:K)) + (C-d) + Flat.width s *
      log (Fintype.card (InfinitePlace K)) ≤ t * log (v.abv (N:K)) + (C-g)) :
    amt S (S.lab u) L (F.fixed N M c) ≤
      ↑(t * log (v.abv (N:K)) + (C-g) + Flat.width s * log 2) := by
  have Nne : (N:K) ≠ 0 := by exact_mod_cast hN.ne'
  have Mne : (M:K) ≠ 0 := by exact_mod_cast hM.ne'
  have h3 (j) : amt S (S.lab u) L (F.amend M c j) ≤
      ↑(t * n * log (v.abv (M:K)) + (C-d)) := by
    rw [F.amend_eq,thermal_smul u ht (pow_ne_zero n Mne),map_pow,log_pow,← mul_assoc,
      WithBot.coe_add]
    exact add_le_add le_rfl ((amt_dom hc u (F.term_integral c j)).trans (F.term_gap c j))
  change amt S (S.lab u) L ((N:A) • F.main - ∑ j, F.amend M c j) ≤ _
  rw [sub_eq_add_neg,WithBot.coe_add]
  apply (amt_add hs hL _).trans
  refine add_le_add (max_le ?_ ?_) le_rfl
  · rw [← map_natCast i N,thermal_smul u ht Nne,WithBot.coe_add]
    exact add_le_add le_rfl h1
  rw [amt_neg]
  exact (amt_sum hs hL h3).trans (WithBot.coe_le_coe.mpr h2)

end Cut
end ErdosWoods.Comparison.Orders.Cascade
