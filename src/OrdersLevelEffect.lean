import OrdersLevelCells

/-!
# The multiplier and the total log width of a whole level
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

theorem movements_factor (j : s.Leaf) :
    factor (V.movements (c:=c) a i β) j =
      ∏ τ, (V.tape j τ).multiplier i := by
  have h (l : List V.Group) :
      factor (l.flatMap (V.part c a β)) j =
        (l.map (fun z => if j = z.1 then (V.run z).p else 1)).prod := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons,factor_append,V.part_factor,ih,
        List.map_cons,List.prod_cons]
  obtain ⟨hn,hu,_⟩ := (V.ordering i).choose_spec
  rw [movements,runs,h,←List.prod_toFinset _ hn,hu,extras,prod_sigma,
    prod_eq_single_of_mem j (mem_univ _) (by
      intro l _ hl
      exact prod_eq_one (fun _ _ => ite_eq_right (Ne.symm hl)))]
  rw [prod_sigma]
  refine prod_congr rfl fun τ _ => ?_
  rw [prod_sigma,Ladder.multiplier]
  refine prod_congr rfl fun l _ => ?_
  rw [Runs.multiplier]
  exact prod_congr rfl fun _ _ => ite_eq_left rfl

theorem level_factor (j : s.Leaf) :
    factor (V.level a b i β) j = V.scale j i := by
  rw [level,factor_append,V.movements_factor,scale,mul_comm]
  simp only [factor,List.map_singleton,List.prod_singleton]
  rfl

theorem level_drift (x : Value K s) :
    Executes (V.level a b i β) x (fun y => ∀ j, Drift β (V.scale j i) (x j) (y j)) :=
  (V.level_stable a b i β x).mono fun y h j => by rw [← V.level_factor a b i β j]; exact h j

theorem movements_length (j : s.Leaf) :
    length (V.movements (c:=c) a i β) j =
      finrank ℚ K * log (factor (V.movements (c:=c) a i β) j) := by
  unfold movements
  induction V.runs i with
  | nil => simp [Schedule.length,factor]
  | cons z l ih =>
    have hL : 0 < (factor (l.flatMap (V.part c a β)) j : ℝ) := by
      exact_mod_cast List.prod_pos (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
        exact (p.reg j).pos)
    have hp : 0 < ((V.run z).p:ℝ) := by exact_mod_cast (V.run z).prime.pos
    rw [List.flatMap_cons,length_append,factor_append,V.part_factor,V.part_length,ih]
    by_cases h : j = z.1
    · rw [ite_eq_left h,ite_eq_left h,Nat.cast_mul,log_mul hp.ne' hL.ne',mul_add]
    · rw [ite_eq_right h,ite_eq_right h,one_mul,zero_add]

theorem level_length [IsGalois ℚ K] (j : s.Leaf) :
    length (V.level a b i β) j = finrank ℚ K * log (V.scale j i) := by
  have h₀ : 0 < (factor (V.movements (c:=c) a i β) j : ℝ) := by
    rw [V.movements_factor]
    exact_mod_cast prod_pos (fun τ _ => V.extra_pos j τ i)
  have h₁ : 0 < ((V.clock.site (some i)).resPrime.val:ℝ) := by
    exact_mod_cast (V.clock.site _).resPrime.property.pos
  rw [←level_factor V a b i β j,level,length_append,factor_append,V.movements_length]
  have hf : factor [V.finish a b i β] j = (V.clock.site (some i)).resPrime.val := by
    rw [factor,List.map_singleton,List.prod_singleton]
    rfl
  rw [hf,Schedule.length,List.map_singleton,List.sum_singleton,Nat.cast_mul,log_mul h₀.ne' h₁.ne',mul_add]
  exact congrArg (_ + ·) (Register.length_finish β (V.clock.free _) (V.clock.safe _))

#print axioms level_length
#print axioms level_drift
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
