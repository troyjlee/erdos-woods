import OrdersShadowInsert

/-!
# Simultaneous shadow estimates for arbitrary packet families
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

theorem pull_combine (s : Finset J) {f : Y → X} (h : E.Local A f) :
    pull (combine R s) h = combine (fun i => pull (R i) h) s := by
  unfold combine pull
  rw [Read.comap_finset_sup (.of_forall fun _ => liftMap h _)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Read.comap_comap (.of_forall fun _ => local_select A B i) (.of_forall fun _ => liftMap h _),
    Read.comap_comap (.of_forall fun _ => liftMap h _) (.of_forall fun _ => local_select E B i)]
  rfl

theorem Transparent.combine_all (h : ∀ i, Transparent A (B i) (R i) (p i) (γ i)) :
    Transparent A (Env.pi B) (combine R Finset.univ) (∑ i, p i) (∑ i, γ i) := by
  intro Y _ _ E f hf T
  dsimp only
  rw [pull_combine R Finset.univ hf]
  exact combine_estimate _ (fun i => Transparent.base (h i) hf) T _

open WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {U : J → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {G : ∀ i, Env (U i)} {f : ∀ i, X → U i}
  (hf : ∀ i, A.Local (G i) (f i))
  (T : ∀ i, Test K ((G i).prod (B i)))

include hf in
omit [Finite X] [Nonempty X] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] in
theorem projection (i : J) :
    (A.prod (Env.pi B)).Local ((G i).prod (B i)) (fun x => (f i x.1,x.2 i)) :=
  fun _ _ _ h => ⟨hf i h.1,h.2 i⟩

def together : Test K (A.prod (Env.pi B)) := ∑ i, (T i).pull (projection hf i)

theorem together_read (L : ScaledModel v κ) :
    (together hf T).read L =
      combine (fun i => pull ((T i).read L) (hf i)) Finset.univ := by
  rw [together,Test.read_sum,combine]
  refine Finset.sup_congr rfl fun i _ => ?_
  unfold pull
  rw [Test.read_pull,
    Read.comap_comap (.of_forall fun _ => liftMap (hf i) _) (.of_forall fun _ => local_select A B i)]
  rfl

theorem together_transparent (L : ScaledModel v κ)
    (h : ∀ i, ∃ p, Transparent (G i) (B i) ((T i).read L) p (γ i)) :
    ∃ p, Transparent A (Env.pi B) ((together hf T).read L) p (∑ i, γ i) := by
  choose p hp using h
  rw [together_read]
  exact ⟨_,Transparent.combine_all _ (fun i => Transparent.base (hp i) (hf i))⟩

#print axioms together_transparent
end ErdosWoods.Comparison.Orders.Tree.Shadow
