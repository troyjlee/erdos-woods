import OrdersSeed
import OrdersPathSafe

/-!
# Bounds on the raw packets between visits

The starting amplitude grows by the product of the site multipliers.
The additive loss from partial runs is independent of the number of visits.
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


def swell (C : ℝ) := C + ModO.repConstant β + 2*(finrank ℚ K * ModO.repConstant β)

theorem train_raw (hf : F.Good B C ε) (hJ : Stable β J)
    (j : s.Leaf) (y : (Tree.Source.run J (F.seed β R a ha q)).X) (i : Fin b) (σ : K →+* ℂ) :
    ‖σ ((Tree.Source.run J (F.seed β R a ha q)).signal.val j i y : K)‖ ≤
      factor J j * (((D^(rate m j*a):ℕ):ℝ) * swell β C) := by
  let x := F.seed β R a ha q
  let z := Tree.Source.project J x y
  have h := x.drift hJ j i y σ
  have hs : ‖σ (x.signal.val j i z:K)‖ ≤ ((D^(rate m j*a):ℕ):ℝ) * (C+ModO.repConstant β) :=
    F.signal_bound β R a ha hf j (fun v => z v j) i σ
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left h _).trans ?_)
  rw [norm_mul,Complex.norm_natCast]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))).trans ?_
  have hd : (1:ℝ) ≤ ((D^(rate m j*a):ℕ):ℝ) :=
    by exact_mod_cast pow_pos (zero_lt_one.trans L.gt) _
  have hp := ModO.repConstant_nonneg β
  have hl : (factor J j:ℝ) - 1 ≤ factor J j * ((D^(rate m j*a):ℕ):ℝ) :=
    (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
  unfold swell
  linarith only [mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ (finrank ℚ K:ℝ) * ModO.repConstant β)]

theorem train_image (hf : F.Good B C ε) (hJ : Stable β J)
    (j : s.Leaf) (y : (Tree.Source.run J (F.seed β R a ha q)).X) (i : Fin b) (σ : K →+* ℂ) :
    ‖σ ((Tree.Source.run J (F.seed β R a ha q)).signal.inputs
      (F.compiler β R hℓ).matrix j i y:K)‖ ≤
      b*(C*(factor J j * (((D^(rate m j*a):ℕ):ℝ) * swell β C))) := by
  simp only [Raw.inputs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _k : Fin b, C*(factor J j * (((D^(rate m j*a):ℕ):ℝ) * swell β C)))
    (Finset.sum_le_sum (fun k _ => ?_)) (by simp)
  rw [norm_mul]
  exact mul_le_mul ((hf j).mat i k σ) (F.train_raw β R a ha hf hJ j y k σ)
    (norm_nonneg _) ((norm_nonneg _).trans ((hf j).mat i k σ))

#print axioms train_image
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
