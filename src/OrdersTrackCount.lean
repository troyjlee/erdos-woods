import OrdersSpotCount

/-! # A polynomial bound for the number of steps and marker indices -/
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


private theorem has_leaf (s : Shape) : Nonempty s.Leaf := by
  induction s with
  | leaf => exact ⟨()⟩
  | fork _ _ hl _ => exact ⟨Sum.inl hl.some⟩

theorem occupied {p : Track n c k} {P : Operation K D s (V.Index n c)}
    (h : P ∈ V.path β p) : P.cells.Nonempty := by
  obtain ⟨⟨a,b,i⟩,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨w,B,rfl⟩ := V.part_mem a β z hz
    exact singleton_nonempty _
  rw [List.mem_singleton.mp h]
  let x : V.Item := ⟨(has_leaf s).some,1,.inr none⟩
  refine ⟨V.aux a x,(V.aux_mem a b i x).mpr ?_⟩
  unfold x
  rw [V.tail_mem]
  exact Ladder.none_mem _ _

theorem lookup_inj {p : Track n c k} (hp : p.legal) :
    Function.Injective (V.history β p).spot := by
  apply Book.injective _ V.scheme _ _ (V.path_ordered β hp)
  · exact fun i => Empty.elim i
  · exact fun i => Empty.elim i

theorem path_count {p : Track n c k} (hp : p.legal) :
    (V.path β p).length ≤ Fintype.card (V.history β p).Index ∧
    Fintype.card (V.history β p).Index ≤ Fintype.card (V.Index n c) := by
  refine ⟨?_,Fintype.card_le_of_injective _ (V.lookup_inj β hp)⟩
  refine (Nat.le_add_left _ _).trans
    (Book.steps_le (Book.empty Unit (V.Index n c)) (fun P => V.occupied β (p:=p)))

theorem address_card :
    Fintype.card (V.Address c) =
      Fintype.card s.Leaf * (Fintype.card Gal(K/ℚ) * (c * Fintype.card ι)) +
      Fintype.card V.Item := by
  simp only [Address,Cell,Item,Fintype.card_sigma,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul]

theorem total_bound [IsGalois ℚ K] :
    (Fintype.card (V.Index n c) : ℝ) ≤
      n * (Fintype.card s.Leaf * (finrank ℚ K * (c * Fintype.card ι)) +
       Fintype.card s.Leaf *
        (finrank ℚ K * (Fintype.card ι + V.clock.level (Fin.last k) / log 2))) := by
  change (Fintype.card (Fin n × V.Address c) : ℝ) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,V.address_card,
    ←Nat.card_eq_fintype_card (α:=Gal(K/ℚ)), IsGalois.card_aut_eq_finrank]
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl V.total_count) (Nat.cast_nonneg _)

#print axioms path_count
#print axioms total_bound
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
