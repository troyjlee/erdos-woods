import SelectedCascadeRotations
import OAI.NumberTheory.Beal.Gauss.BatchArch
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Cone.Ordinary

/-!
# Simultaneous deformations of a full trial

The deformation can mix coordinates between sensors. We retain the
layout and the output indices as they were before mixing.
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

variable {K A ν X J : Type} [Field K] [NumberField K] [Field A] [Finite X]
  {i : K →+* A} {S : Gauss.System i} {T : Trial A ν X} {n : ℕ}

structure Deform (K : Type) [Field K] (T : Trial A ν X) where
  entry : InfinitePlace K → X → (∀ s, T.idx s) → MvPolynomial (Option ν) A
  specialize : ∀ v x j, atOne A ν (entry v x j) = T.gears.coeff x j

namespace Deform

variable (Q : Deform K T)

abbrev gears (v : InfinitePlace K) : Fam (MvPolynomial (Option ν) A) X where
  idx := T.gears.idx
  lay := T.gears.lay
  coeff := Q.entry v

def batch (R : Rows X) (r : ℝ) (U : Finset (Fin n → X)) (v : InfinitePlace K) :=
  (((Fam.view _ (T.listen R r)).tmul (Q.gears v)).batch U).total

omit [NumberField K] in
theorem batch_atOne (R : Rows X) (r : ℝ) (U : Finset (Fin n → X))
    (v : InfinitePlace K) : atOne A ν ∘ Q.batch R r U v = (T.batchTape R r U).total := by
  funext j
  simp only [Function.comp_apply,batch,Trial.batchTape,Trial.tape,Fam.total_apply,
    Fam.batch,Fam.tpi,Fam.tmul,Fam.comap,Fam.view,Fam.basis,gears,map_sum,
    map_prod,map_mul,apply_ite (atOne A ν),map_one,map_zero,Q.specialize]

variable [Finite ν] {d : Shift K ν}

/-- The first state's input before taps. -/
def Offers (Q : Deform K T) (S : Gauss.System i) (d : Shift K ν)
    (B : (K →+* ℂ) → Body S.cold.lab X) : Prop :=
  ∀ σ, ∃ Z : Fam S.B X, (B σ).Gen Z ∧ Z.Sim S.cold.lab.int
    ((Q.gears (InfinitePlace.mk σ)).mapCoeff (S.arena.eval (d.first σ)))

def seen (T : Trial A ν X) (S : Gauss.System i) (b : Body S.cold.lab X) :=
  Body.view S.cold.lab T.tap + b

omit [Finite ν] in
theorem seen_sep (b : Body S.cold.lab X) : (seen T S b).Sep :=
  (Body.sep_view (V := T.tap) (fun x y => T.sep x y)).add_right _

variable {B : (K →+* ℂ) → Body S.cold.lab X} [Costs] [Nonempty X]

private theorem cost_sim {Y : Type} [Finite Y] {f g : Fam S.B Y}
    {b : Body S.cold.lab Y} (hf : b.Gen f) (hfg : f.Sim S.cold.lab.int g)
    (hn : g.total ≠ 0) : S.cold.price.real g.lay g.total ≤ b.ord := by
  rw [Costs.ord_eq hf]
  have h := Cone.Proof.val_le_of_sim (L:=S.cold.lab) hfg
  exact WithBot.coe_le_coe.mp ((S.cold.price.val_eq_real _ hn).symm.le.trans
    (h.trans (S.cold.price.val_le_real ..)))

theorem batch_bound (hS : Core S) (ho : Q.Offers S d B)
    (R : Rows X) (r : ℝ) {U : Finset (Fin n → X)} (h : U.Nonempty)
    (σ : K →+* ℂ) :
    poly S.arena S.cold (T.batchTape R r U).lay
      (Q.batch R r U (InfinitePlace.mk σ)) (d.first σ) ≤
      n * ((seen T S (B σ)).backed R r).ord := by
  obtain ⟨Z,hZ,hg⟩ := ho σ
  let Y := Fam.view S.B (T.listen R r)
  let G := (Q.gears (InfinitePlace.mk σ)).mapCoeff (S.arena.eval (d.first σ))
  have hgen : ((seen T S (B σ)).backed R r).Gen (Y.tmul Z) := by
    rw [seen,Body.backed,add_right_comm,← Body.view_sup]
    exact (Body.view_gen _ _).add hZ
  have hsim : ((Y.tmul Z).batch U).Sim S.cold.lab.int ((Y.tmul G).batch U) :=
    Fam.Sim.tpi fun j => ((Fam.sim_refl Y).tmul hg).comap _
  have he : ((Y.tmul G).batch U).total =
      S.arena.eval (d.first σ) ∘ Q.batch R r U (InfinitePlace.mk σ) :=
    funext fun j => Fam.total_batch_map (V:=T.listen R r) (Q.gears (InfinitePlace.mk σ))
      (S.arena.eval (d.first σ)) U j
  have hne : Q.batch R r U (InfinitePlace.mk σ) ≠ 0 := by
    intro hz
    exact T.batchTape_ne R r h ((Q.batch_atOne R r U (InfinitePlace.mk σ)).symm.trans
      (by rw [hz];funext; exact map_zero _))
  refine le_trans ?_ (Costs.ord_batch_le (seen T S (B σ)) R r h)
  have hw := cost_sim (S:=S) (hgen.batch U) hsim
    (fun hz => eval_ne (hS.cold_good.inj (d.first σ)) hne (he.symm.trans hz))
  exact le_trans (le_of_eq (congrArg (S.cold.price.real ((Y.tmul G).batch U).lay) he.symm)) hw

end Deform
end ErdosWoods.Comparison.Orders.Cascade
