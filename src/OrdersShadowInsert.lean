import OrdersShadowSwap

/-!
# Exact insertion cost on a simultaneous family of shadow readings
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Shadow
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal Cone ProbeCalculus SectorTap
open scoped Classical

variable {X Y J : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {A : Env X} {E : Env Y}
variable {D : J → Type} [Fintype J] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
  {B : ∀ i, Env (D i)}
variable {p γ : J → ℝ}
variable (R : ∀ i, Reading L (A.prod (B i)))

variable {s : Finset J} {i : J}

theorem insert_reading (T : Reading L A) (hi : i ∉ s) :
    (((T.left (fun _ => Env.pi B) ⊔ combine R (insert i s)).left
      (fun _ => B i)).comap (B:=fun _ =>
      (A.prod (Env.pi B)).prod (B i)) (fun _ => exchange i)) =
      (T.left (fun _ => Env.pi B) ⊔ combine R s).left (fun _ => B i) ⊔
        pull (R i) (Env.local_fst (B:=Env.pi B)) := by
  have he : combine R (insert i s) =
      combine R s ⊔ (R i).comap (fun _ z => (z.1,z.2 i)) := by
    rw [combine,Finset.sup_insert,sup_comm];rfl
  let h := (exchange_iso A B i).local
  have hf : ((A.prod (Env.pi B)).prod (B i)).Local (A.prod (Env.pi B))
      (fun z => ((exchange i) z).1) := Env.local_fst.comp h
  have hl (R T : Reading L (A.prod (Env.pi B))) :
      (R ⊔ T).left (fun _ => B i) = R.left (fun _ => B i) ⊔ T.left (fun _ => B i) :=
    Read.comap_sup (.of_forall fun _ => Env.local_fst) _ _
  rw [he,←sup_assoc,hl,hl,Read.comap_sup (.of_forall fun _ => h),
    Read.comap_sup (.of_forall fun _ => h),combine_swap R hi]
  refine congrArg₂ (· ⊔ ·) (congrArg (· ⊔ _) ?_) ?_
  · unfold Read.left
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => h),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hf),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => Env.local_fst)]
    rfl
  · unfold pull Read.left
    rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => h),
      Read.comap_comap (.of_forall fun _ => local_select A B i) (.of_forall fun _ => hf)]
    simp [exchange,Prod.map_def]

theorem insert_cost (T : Reading L A) (hi : i ∉ s) :
    (T.left (fun _ => Env.pi B) ⊔ combine R (insert i s)).cost =
      ((T.left (fun _ => Env.pi B) ⊔ combine R s).left (fun _ => B i) ⊔
        pull (R i) (Env.local_fst (B:=Env.pi B))).cost := by
  rw [←insert_reading R T hi,
    Read.cost_comap (.of_forall fun _ => exchange_iso A B i),Read.cost_left]

theorem combine_estimate (h : ∀ i, Transparent A (B i) (R i) (p i) (γ i))
    (T : Reading L A) (s : Finset J) :
    let U := T.left (fun _ => Env.pi B) ⊔ combine R s
    T.cost + Asymptotic.const u (∑ i ∈ s, p i) ≤ U.cost ∧
      U.cost ≤ T.cost + Asymptotic.const u ((∑ i ∈ s, p i) + (∑ i ∈ s, γ i)) := by
  induction s using Finset.induction_on with
  | empty => simp [combine,Read.cost_left]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    obtain ⟨h₀,h₁⟩ := h i (Env.local_fst (B:=Env.pi B))
      (T.left (fun _ => Env.pi B) ⊔ combine R s)
    rw [insert_cost R T hi,Finset.sum_insert hi,Finset.sum_insert hi,
      add_comm (p i),add_comm (γ i),map_add,←add_assoc,add_add_add_comm,
      map_add,←add_assoc T.cost]
    exact ⟨(add_le_add ih.1 le_rfl).trans h₀,h₁.trans (add_le_add ih.2 le_rfl)⟩

#print axioms combine_estimate
end ErdosWoods.Comparison.Orders.Tree.Shadow
