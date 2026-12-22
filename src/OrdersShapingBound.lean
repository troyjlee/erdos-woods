import OrdersShaping
import OAI.NumberTheory.Beal.SectorTap.SweepBasis

/-!
# Amplitude estimates uniform in the starting width and the block size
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

def growth (a : ℕ) (j : s.Leaf) (t : ℝ) :=
  log ((D^(rate m j*a):ℕ):ℝ) + log b + t

theorem growth_nonneg (F : Family v D b d s m) (hD : 0 < D) (ht : 0 ≤ t) :
    ∀ j : s.Leaf, 0 ≤ growth (D:=D) (b:=b) (m:=m) a j t := by
  intro j
  have hb := F.hb
  exact add_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast pow_pos hD _))
    (Real.log_nonneg (by exact_mod_cast hb))) ht

theorem signal_bound (ha : 0 < a) (hf : F.Good B C ε)
    (j : s.Leaf) (x : F.Letters R a ha j) :
    Small (((D^(rate m j*a):ℕ):ℝ) * (C+ModO.repConstant β)) (F.signal β R a ha j x) := by
  intro i σ
  let w := (R.equiv β (F.widths a ha) m j (F.matrix j)
    (part_le _ _ _ (F.balanced a ha))).symm x
  refine ((F.matrix j).norm_le β w (zero_lt_one.trans L.gt) i σ).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add ((hf j).signal w.1 i σ) le_rfl)
    (Nat.cast_nonneg _)

theorem image_bound (ha : 0 < a) (hf : F.Good B C ε)
    (j : s.Leaf) (x : F.Letters R a ha j) :
    Small (b*(C*(((D^(rate m j*a):ℕ):ℝ) * (C+ModO.repConstant β)))) (F.image β R a ha j x) := by
  intro i σ
  simp only [image,Matrix.mulVec,dotProduct,map_sum,map_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _k : Fin b, C*(((D^(rate m j*a):ℕ):ℝ) * (C+ModO.repConstant β)))
    (Finset.sum_le_sum (fun k _ => ?_)) (by simp)
  rw [norm_mul]
  exact mul_le_mul ((hf j).mat i k σ) (F.signal_bound β R a ha hf j x k σ)
    (norm_nonneg _) ((norm_nonneg _).trans ((hf j).mat i k σ))

variable {c : ℝ}

def Converts (β : Basis ι ℤ (𝓞 K)) (c : ℝ) :=
  ∀ (x : 𝓞 K) (t : ℝ), (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp t) →
    ∀ i, |(β.equivFun x i : ℝ)| ≤ exp (t+c)

def fixed (C c : ℝ) := C*(C+ModO.repConstant β)+c

def code (ha : 0 < a) (hf : F.Good B C ε) (hc : Converts β c) :
    Circuit.Code β (Digit.twist (b:=b) R.δ)
      (R.deck (F.widths a ha) m) s (fun j => growth (D:=D) (b:=b) (m:=m) a j (fixed β C c)) where
  φ := R.coeff (F.widths a ha) m
  multiplies := R.correct (F.widths a ha) m
  lift := F.image β R a ha
  decode j x i := congrFun (F.source β R a ha j x) i
  size j x i k := by
    unfold growth fixed
    rw [←add_assoc _ _ c]
    refine hc _ _ (fun σ => ?_) k
    have hd := zero_lt_one.trans L.gt
    have hb := F.hb
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by positivity)]
    refine (F.image_bound β R a ha hf j x i σ).trans ?_
    rw [show (b:ℝ) * (C * (((D^(rate m j*a):ℕ):ℝ) * (C+ModO.repConstant β))) =
       ((D^(rate m j*a):ℕ):ℝ) * b * (C*(C+ModO.repConstant β)) by ring]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)

#print axioms code
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
