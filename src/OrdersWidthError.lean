import OrdersLengthCharge

/-! # Error incurred in aligning complete residue periods -/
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

open Cone WindowPrice
open Filter

variable {N U ℓ ρ η : ℝ} {I : Sector}
  {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]


theorem movement_error :
    V.scheme.excess (V.movements (c:=c) a i β) = 0 := by
  unfold Cells.excess
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hP
  obtain ⟨u,F,rfl⟩ := V.part_mem a β z hz
  apply Cells.extra_insert
  exact V.spot_length a z u

theorem finish_error [IsGalois ℚ K] :
    V.scheme.extra (V.finish a b i β) ≤ Fintype.card s.Leaf * (finrank ℚ K * ((i.val:ℝ)*δ)) := by
  change (∑ j : s.Leaf, (V.finish a b i β).length j) - V.scheme.amount (V.close a b i) ≤ _
  rw [amount_close,← Finset.sum_sub_distrib,← nsmul_eq_mul,←card_univ,
    ←Finset.sum_const]
  apply sum_le_sum
  intro j _
  have hc := sum_le_sum (s:=univ) (fun τ _ => ((V.tape j τ).bounds i).2)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at hc
  rw [sub_le_iff_le_add',Operation.length]
  convert hc using 1
  exact Register.length_finish β (V.clock.free _) (V.clock.safe _)

theorem turn_error [IsGalois ℚ K] (hd : 0 ≤ δ) :
    V.scheme.excess (V.level a b i β) ≤ Fintype.card s.Leaf * (finrank ℚ K * ((k:ℝ)*δ)) := by
  rw [level,Cells.excess_append,V.movement_error,zero_add]
  simp only [Cells.excess,List.map_singleton,List.sum_singleton]
  apply (V.finish_error a b i β).trans
  have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  gcongr

theorem path_error [IsGalois ℚ K] (p : Track n c k) (hd : 0 ≤ δ) :
    V.scheme.excess (V.path β p) ≤
      p.length * (Fintype.card s.Leaf * (finrank ℚ K * ((k:ℝ)*δ))) := by
  induction p with
  | nil => simp [path,Cells.excess]
  | cons z p ih =>
    rw [path,List.flatMap_cons,Cells.excess_append,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add ih (V.turn_error z.1 z.2.1 z.2.2 β hd)

#print axioms path_error
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
