import SelectedCascadeSystem

/-!
# Monomial changes of input variables in a Gauss trial

A good price realizes the maximum over all tuples of prescribed absolute
values. Thus an invertible triangular monomial substitution preserves
the price. The inverse may contain negative powers as it is used only
on the nonzero torus.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter Topology

variable {A B X ν η : Type} [Field A] [Field B] {T : Trial A ν X}

structure Rewire (T : Trial A ν X) (η : Type) where
  entry : ∀ s, T.idx s → X → MvPolynomial η A
  unit : ∀ s, ∃ k, ∀ x, entry s k x = 1
  integral : ∀ s k x, entry s k x ∈ intPoly η A

namespace Rewire

variable (r : Rewire T η)

def trial : Trial A η X := { T with
  coeff := r.entry, unit := r.unit, integral := r.integral }

def reverse : Rewire r.trial ν := ⟨T.coeff,T.unit,T.integral⟩

def Lifts (w : ν → ℝ) (u : η → ℝ) : Prop :=
  ∀ {B : Type} [Field B] (p : PriceAt B) (e : A →+* B)
    (y : η → B), (∀ i, p.av (y i) = exp (-u i)) →
    ∃ z : ν → B, (∀ i, p.av (z i) = exp (-w i)) ∧
      ∀ s k x, MvPolynomial.eval₂Hom e z (T.coeff s k x) =
        MvPolynomial.eval₂Hom e y (r.entry s k x)

variable [Finite ν] [Finite η] [Finite X] [Nonempty X] [Costs]
    {w : ν → ℝ} {u : η → ℝ} {a : Arena A B} {p : PriceAt B}

theorem price_le (ha : Good a p) (h : r.Lifts w u) :
    r.trial.price a p u ≤ T.price a p w := by
  obtain ⟨z,hz,he⟩ := h p a.emb (a.x u) (ha.generic.av_x u)
  have hd : Dominates a p a p := fun _ _ _ => le_rfl
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine le_of_tendsto_of_tendsto' (r.trial.tendsto_stage _ hR.symm ..)
    (T.tendsto_stage _ hR.symm ..) fun b => ?_
  rw [Trial.stage,Trial.stage,r.trial.tape_ord,T.tape_ord]
  refine sub_le_sub ?_ le_rfl
  have heq : MvPolynomial.eval₂Hom a.emb z ∘ (T.tape R b).total =
      a.eval u ∘ (r.trial.tape R b).total := by
    let :=  Fintype.ofFinite X
    funext k
    change MvPolynomial.eval₂Hom a.emb z ((T.tape R b).total k) =
      a.eval u ((r.trial.tape R b).total k)
    erw [Fam.total_apply,Fam.total_apply]
    simp only [Trial.tape,Trial.gears,
      Fam.tmul,Fam.tpi,Fam.atom,Fam.view,Fam.basis,map_sum,map_prod,map_mul,
      map_one,map_zero,apply_ite (MvPolynomial.eval₂Hom _ _),apply_ite (a.eval _),he]
    rfl
  have hn := eval_ne (ha.inj u) (r.trial.tape_ne R b)
  rw [← heq] at hn
  have hh := hd.eval ha (T.tape R b).lay (T.tape_int R b) z w hz hn
  rw [heq] at hh
  exact hh

theorem price_eq (ha : Good a p) (h : r.Lifts w u) (hr : r.reverse.Lifts u w) :
    r.trial.price a p u = T.price a p w :=
  le_antisymm (r.price_le ha h) (r.reverse.price_le ha hr)

end Rewire
end ErdosWoods.Comparison.Orders.Cascade
