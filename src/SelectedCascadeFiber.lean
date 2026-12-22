import SelectedCascadeClear

/-!
# Decomposition into cheap and expensive terms in one exponent fiber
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

theorem sum_norm {I : Type} (τ : A →+* ℂ) (E : Finset I)
    (f : I → X → A) {b c : ℝ} (hb : log E.card ≤ b)
    (h : ∀ e ∈ E, (∑ x, ‖τ (f e x)‖) ≤ exp c) :
    ∑ x, ‖τ ((∑ e ∈ E, f e) x)‖ ≤ exp (c+b) := by
  have hd : (E.card:ℝ) ≤ exp b := by
    rcases E.eq_empty_or_nonempty with rfl|he
    · simp [exp_pos b |>.le]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast he.card_pos)).mp hb
  simp only [Finset.sum_apply,map_sum]
  calc
    _ ≤ ∑ x, ∑ e ∈ E, ‖τ (f e x)‖ := sum_le_sum fun x _ => norm_sum_le ..
    _ ≤ E.card * exp c := by
      rw [sum_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ h
    _ ≤ _ := by rw [exp_add,mul_comm]; gcongr

omit [NumberField K] in
theorem local_cauchy {Q : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ}
    {M : (K →+* ℂ) → ℝ} {b : ℝ} (hb : PolyArch i Q (fun _ _ => 0) (fun _ => b))
    {v : InfinitePlace K}
    (h : ∀ τ : A →+* ℂ, InfinitePlace.mk (τ.comp i) = v → ∀ z,
      (∀ j, ‖z j‖ = exp (r (τ.comp i) j)) → anorm τ z Q ≤ exp (M (τ.comp i)))
    (n : ℕ) (e : ν →₀ ℕ)
    (τ : A →+* ℂ) (hτ : InfinitePlace.mk (τ.comp i) = v) :
    (∑ x, ‖τ (coeff (tpow Q n) e x)‖) ≤ exp (n*M (τ.comp i) - wt e (r (τ.comp i))) := by
  have g : PolyArch i Q (fun σ => if InfinitePlace.mk σ = v then r σ else 0)
      (fun σ => if InfinitePlace.mk σ = v then M σ else b) := by
    intro ρ z hz
    dsimp only
    split
    next hv => exact h ρ hv z (by simpa [hv] using hz)
    next hv => exact hb ρ z (by simpa [hv] using hz)
  simpa only [hτ,ite_true] using (g.pow n).cauchy e τ

def fiber (Q : X → MvPolynomial (Option ν) A) (n : ℕ) (m : ν →₀ ℕ) :=
  (powers Q n).filter fun e => e.some = m

def cheap (S : Gauss.System i) (L : Layout Plane X) (n : ℕ) (b : ℝ)
    (Q : X → MvPolynomial (Option ν) A) (e : Option ν →₀ ℕ) : Prop :=
  amt S S.cold (L.pow n) (coeff (tpow Q n) e) ≤ ↑b

def discarded (S : Gauss.System i) (L : Layout Plane X) (n : ℕ)
    (m : ν →₀ ℕ) (b : ℝ) (Q : X → MvPolynomial (Option ν) A) : (Fin n → X) → A :=
  ∑ e ∈ fiber Q n m with cheap S L n b Q e, coeff (tpow Q n) e

variable {Q : X → MvPolynomial (Option ν) A} {n : ℕ} {m : ν →₀ ℕ} {b ε : ℝ}

theorem retained {P : X → MvPolynomial ν A} (h : atOne A ν ∘ Q = P) :
    coeff (tpow P n) m - discarded S L n m b Q =
    ∑ e ∈ fiber Q n m with ¬ cheap S L n b Q e, coeff (tpow Q n) e := by
  rw [sub_eq_iff_eq_add,add_comm,slice_coeff h _ (supported Q n)]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem cheap_sub (Q : X → MvPolynomial (Option ν) A) :
    (fiber Q n m).filter (cheap S L n b Q) ⊆ powers Q n :=
  (filter_subset ..).trans (filter_subset ..)

theorem discarded_bound (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (h : Small (Flat.width s) ε n (powers Q n)) :
    amt S S.cold (L.pow n) (discarded S L n m b Q) ≤ ↑(b+n*ε) := by
  let U := (fiber Q n m).filter (cheap S L n b Q)
  have hw := S.cold.price.width_nonneg _ hs
  have hu : Small (Flat.width s) ε n U := h.subset (cheap_sub Q) hw
  unfold discarded
  rw [sum_subtype U (p:=fun e => e ∈ U) (fun _ => Iff.rfl)]
  apply (amt_sum hs ((L.supp_pow n).trans hL)
    (fun e : U => (show amt S S.cold (L.pow n) (coeff (tpow Q n) e.val) ≤ ↑b
      from (mem_filter.mp e.property).2))).trans
  rw [WithBot.coe_le_coe,Fintype.card_coe]
  exact add_le_add le_rfl hu.cost

theorem discarded_clear {D : ℕ}
    (h : ∀ x, MvPolynomial.C (D:A) * Q x ∈ intPoly (Option ν) A)
    (x : Fin n → X) : IsIntegral ℤ ((D:A)^n * discarded S L n m b Q x) := by
  rw [discarded,Finset.sum_apply,mul_sum]
  exact IsIntegral.sum _ fun e _ => clear_coefficient h n e x

theorem discarded_arch {W R : ℝ} (hW : 0 ≤ W)
    (h : Small W ε n (powers Q n))
    (hr : PolyArch i Q (fun _ _ => 0) (fun _ => R)) :
    Arch i (discarded S L n m b Q) (fun _ => n*(R+ε)) := by
  intro τ
  rw [mul_add]
  apply sum_norm τ _ _ (h.subset (cheap_sub Q) hW).log_size
  intro e _
  simpa only [← Pi.zero_def,map_zero,sub_zero] using (hr.pow n).cauchy e τ

end ErdosWoods.Comparison.Orders.Cascade
