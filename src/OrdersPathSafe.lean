import OrdersPrefixRuns
import OrdersTrack

/-!
# Intermediate control along a sequence of positions
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))


theorem part_safe (z : V.Group) : Safe β (V.part c a β z) :=
  Sites.visits_safe (S:=(V.run z).digits) β _ _ _ (V.run z).prime
    (V.visiting (c:=c) a z).choose_spec.1

theorem level_safe : Safe β (V.level a b i β) :=
  (Safe.flatMap _ _ fun z _ => V.part_safe a β z).append
    (.single (V.finish_stable a b i β))

theorem path_safe (p : Track n c k) : Safe β (V.path β p) :=
  Safe.flatMap _ _ (fun z _ => V.level_safe z.1 z.2.1 z.2.2 β)

variable [IsGalois ℚ K]

theorem pitch_ceiling (hd : 0 ≤ δ) (j : s.Leaf) :
    log (V.scale j i) ≤ V.clock.level (Fin.last k) + M.high + k*δ := by
  have hk : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine le_of_mul_le_mul_left ((V.accurate j i).2.trans ?_)
    (by exact_mod_cast Module.finrank_pos : (0:ℝ) < finrank ℚ K)
  rw [mul_add,width,marked,←sum_add_distrib]
  apply add_le_add
  · refine (sum_le_sum (fun τ (_ : τ ∈ univ) =>
      add_le_add (V.tape j τ).total (M.payment_le (A j τ i)))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  · gcongr

theorem path_ceiling (p : Track n c k) (hd : 0 ≤ δ) (j : s.Leaf) :
    log (factor (V.path β p) j) ≤
      p.length * (V.clock.level (Fin.last k) + M.high + k*δ) := by
  induction p with
  | nil => simp [path,factor]
  | cons z p ih =>
    have hp := factor_pos (V.path β p) j
    have hn := V.scale_pos j z.2.2
    rw [path,List.flatMap_cons,factor_append,V.level_factor,Nat.cast_mul,log_mul
      (by positivity) (by exact_mod_cast hp.ne'),List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add ih (V.pitch_ceiling z.2.2 hd j)

#print axioms path_ceiling
#print axioms path_safe
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
