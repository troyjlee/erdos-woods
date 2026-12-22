import SelectedCascadeFiber

/-!
# The surviving part of a deformed Newton fiber

A coefficient which is too expensive to discard has a lower bound
on its radius weight. Cauchy's estimate at the specified infinite place
then gives the two-state comparison.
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
variable [Finite ν]
namespace Shift

def gain (d : Shift K ν) (S : Gauss.System i) (f : Profile S ν)
    (g : (K →+* ℂ) → ℝ) (c : ℝ) (σ : K →+* ℂ) :=
  (g σ - c) + d.q * (f S.cold (d.second σ) - c)

def firstCost (d : Shift K ν) (S : Gauss.System i) (L : Layout Plane X)
    (Q : InfinitePlace K → X → MvPolynomial (Option ν) A) (σ : K →+* ℂ) :=
  poly S.arena S.cold L (Q (InfinitePlace.mk σ)) (d.first σ)

def Formula (d : Shift K ν) (S : Gauss.System i) (V : Finset (FinPlace K))
    (M : (K →+* ℂ) → ℝ) (f : Profile S ν) (g : (K →+* ℂ) → ℝ) (c : ℝ) : Prop :=
  (∑ v ∈ V, v.place.weight * S.mean v d.t (fun u => c - f (S.lab u) d.w)) ≤
    𝔼 σ, (d.t * M σ + d.gain S f g c σ)

def Torus (d : Shift K ν) (i : K →+* A)
    (Q : InfinitePlace K → X → MvPolynomial (Option ν) A) (M : (K →+* ℂ) → ℝ) : Prop :=
  ∀ (τ : A →+* ℂ) (z : Option ν → ℂ),
    (∀ j, ‖z j‖ = exp (d.radius (τ.comp i) j)) →
    anorm τ z (Q (InfinitePlace.mk (τ.comp i))) ≤ exp (M (τ.comp i))

variable {P : X → MvPolynomial ν A} {Q : InfinitePlace K → X → MvPolynomial (Option ν) A}
    {d : Shift K ν} {n : ℕ} {m : ν →₀ ℕ} {ε C : ℝ} {M : (K →+* ℂ) → ℝ}

theorem pay (hS : Core S) (hP : P ≠ 0)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hQ : ∀ v, atOne A ν ∘ Q v = P)
    (hε : ∀ v, Small (Flat.width s) ε n (powers (Q v) n))
    (hm : PowerCoeff L P ε n m)
    (hc : C = S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m))
    (hl : n * poly S.arena S.cold L P d.w ≤ C - wt m d.w + n * ε)
    (σ : K →+* ℂ) {e : Option ν →₀ ℕ} (he : e.some = m)
    (h : ¬cheap S L n (C-2*n*ε) (Q (InfinitePlace.mk σ)) e) :
    -(wt e (d.radius σ)) ≤ n *
      ((d.gain S (S.polyProf L P) (d.firstCost S L Q)
        (poly S.arena S.cold L P d.w) σ + (4+2*d.q)*ε) / d.t) := by
  let v := InfinitePlace.mk σ
  have ht : Q v ≠ 0 := by
    intro hz
    exact hP ((hQ v).symm.trans (by rw [hz];ext;simp))
  have hh : coeff (tpow (Q v) n) e ≠ 0 := by
    intro hz
    exact h (by change amt S S.cold _ (coeff (tpow (Q v) n) e) ≤ _;rw [hz]; simp)
  rw [cheap,amt_coe hh,WithBot.coe_le_coe,not_le] at h
  have hw := power_bound ht hs hL (hε v) hh hS.cold_good (d.first σ)
  have hw₂ := hm.le hS.cold_good (d.second σ)
  rw [← hc] at hw₂
  rw [← mul_div_assoc,le_div_iff₀' d.ht,mul_neg,balance,he]
  unfold gain System.polyProf firstCost
  dsimp only [v] at hw
  linarith only [h,hw,hl,mul_le_mul_of_nonneg_left hw₂ d.hq,
    mul_le_mul_of_nonneg_left hl d.hq]

def rate (d : Shift K ν) (S : Gauss.System i) (L : Layout Plane X)
    (P : X → MvPolynomial ν A) (Q : InfinitePlace K → X → MvPolynomial (Option ν) A)
    (M : (K →+* ℂ) → ℝ) (ε : ℝ) (σ : K →+* ℂ) : ℝ :=
  M σ + ((d.gain S (S.polyProf L P) (d.firstCost S L Q)
    (poly S.arena S.cold L P d.w) σ + (4+2*d.q)*ε) / d.t) + ε

theorem bound (hS : Core S) (hP : P ≠ 0)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hQ : ∀ v, atOne A ν ∘ Q v = P)
    (hε : ∀ v, Small (Flat.width s) ε n (powers (Q v) n))
    (hm : PowerCoeff L P ε n m)
    (hc : C = S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m))
    (hl : n * poly S.arena S.cold L P d.w ≤ C - wt m d.w + n * ε)
    {R : ℝ} (hr : ∀ v, PolyArch i (Q v) (fun _ _ => 0) (fun _ => R))
    (ha : d.Torus i Q M) (τ : A →+* ℂ) :
    (∑ x, ‖τ ((coeff (tpow P n) m - discarded S L n m (C-2*n*ε)
        (Q (InfinitePlace.mk (τ.comp i)))) x)‖) ≤ exp (n*d.rate S L P Q M ε (τ.comp i)) := by
  let σ := τ.comp i
  let v := InfinitePlace.mk σ
  let U := (fiber (Q v) n m).filter fun e => ¬cheap S L n (C-2*n*ε) (Q v) e
  have hU : U ⊆ powers (Q v) n := (filter_subset ..).trans (filter_subset ..)
  have hh := (hε v).subset hU (S.cold.price.width_nonneg _ hs)
  rw [retained (hQ v),rate,mul_add]
  refine sum_norm τ U _ hh.log_size fun e he => ?_
  have hp := pay hS hP hs hL hQ hε hm hc hl σ (mem_filter.mp (mem_filter.mp he).1).2
    (mem_filter.mp he).2
  have h₁ := local_cauchy (r:=d.radius) (M:=M) (v:=v) (hr v)
    (fun ρ h z hz => by rw [← h]; exact ha ρ z hz) n e τ rfl
  apply h₁.trans
  rw [exp_le_exp,mul_add]
  exact sub_le_iff_le_add'.mpr (by linarith)

end Shift
end ErdosWoods.Comparison.Orders.Cascade
