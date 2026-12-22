import OrdersTrain

/-!
# Logarithmic length after adjoining the scale of a train
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
open Tiling Filter
variable {ρ δ e t' H M : ℝ} {k z c' : ℕ} {ι' : Type} [Fintype ι']
  {mesh : Mesh ι'} {A' : Pattern K s k ι'}
  (V : Palette D mesh A' δ) (p : Palette.Track z c' k)
  (hℓ : 0 ≤ ℓ)

open Schedule
variable {χ : Type} {J J' : Steps K D s χ}


def headroom (C c : ℝ) := C*swell β C+c

theorem train_width (hf : F.Good B C ε) (hC : 0 ≤ C)
    (hc : Converts β c) (hc' : 0 ≤ c) (hJ : Stable β J) (j : s.Leaf) :
    (F.compiler β R hℓ).width (Tree.Source.run J (F.seed β R a ha q)) j ≤
      growth (D:=D) (m:=m) (b:=b) a j (headroom β C c) + log (factor J j) := by
  have hp := ModO.repConstant_nonneg β
  have hfn := factor_pos J j
  have hd := zero_lt_one.trans L.gt
  have hb := F.hb
  apply Method.width_le
  · exact add_nonneg (F.growth_nonneg a hd (show 0 ≤ headroom β C c by
      unfold headroom swell; positivity) j) (Real.log_nonneg (by exact_mod_cast hfn))
  intro y i k
  dsimp only
  unfold growth headroom
  rw [←add_assoc _ _ c,add_right_comm _ c]
  refine hc _ _ (fun σ => ?_) k
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by positivity),
    Real.exp_log (by positivity),Real.exp_log (by positivity)]
  refine (F.train_image β R a ha hℓ hf hJ j y i σ).trans ?_
  have h : C*swell β C ≤ exp (C*swell β C) :=
    (Real.add_one_le_exp _).trans' (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ ((D^(rate m j*a):ℕ):ℝ) * b * factor J j)]

def startup (C c ℓ : ℝ) :=
  ((2^m*a:ℕ):ℝ)*log D + Fintype.card s.Leaf*(log b + headroom β C c) +
    gates s * (2*log b + scale β R.δ + 3*ℓ)

theorem train_length (hf : F.Good B C ε) (hC : 0 ≤ C)
    (hc : Converts β c) (hc' : 0 ≤ c) (hm : s.height ≤ m) (hJ : Stable β J) :
    (F.compiler β R hℓ).length (Tree.Source.run J (F.seed β R a ha q)) ≤
      startup (m:=m) (s:=s) (b:=b) β R a C c ℓ + ∑ j : s.Leaf, log (factor J j) := by
  unfold Method.length runLength
  refine (add_le_add_left (Finset.sum_le_sum (s:=Finset.univ)
    fun j _ => F.train_width β R a ha hℓ hf hC hc hc' hJ j) _).trans_eq ?_
  rw [Finset.sum_add_distrib,summed _ hm, add_right_comm]
  rfl

#print axioms train_length
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
