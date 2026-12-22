import OrdersC4

/-!
# Swapping an unused shadow with a fresh copy

The base reading may couple all packets. Only the shadow digit of
the next packet must be absent from the readings already inserted.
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

def exchange (i : J) : ((X × ((j : J) → D j)) × D i) ≃ ((X × ((j : J) → D j)) × D i) where
  toFun z := ((z.1.1, Function.update z.1.2 i z.2),z.1.2 i)
  invFun z := ((z.1.1, Function.update z.1.2 i z.2),z.1.2 i)
  left_inv z := by simp
  right_inv z := by simp

omit [Finite X] [Nonempty X] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] in
theorem exchange_iso (A : Env X) (B : ∀ i, Env (D i)) (i : J) :
    ((A.prod (Env.pi B)).prod (B i)).IsIso ((A.prod (Env.pi B)).prod (B i))
      (exchange i) := by
  have h : ((A.prod (Env.pi B)).prod (B i)).Local
      ((A.prod (Env.pi B)).prod (B i)) (exchange i) := by
    intro j x y he
    refine ⟨⟨he.1.1,?_⟩,he.1.2 i⟩
    intro k
    by_cases hk : k = i
    · subst k
      simpa [exchange] using he.2
    · simpa [exchange,hk] using he.1.2 k
  intro j x y
  exact ⟨fun a => h a,fun a => (exchange i).left_inv x ▸
    (exchange i).left_inv y ▸ @h j _ _ a⟩

def combine (s : Finset J) : Reading L (A.prod (Env.pi B)) :=
  s.sup fun i => (R i).comap fun _ w => (w.1,w.2 i)

omit [Finite X] [Nonempty X] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] in
theorem local_select (A : Env X) (B : ∀ i, Env (D i)) (i : J) :
    (A.prod (Env.pi B)).Local (A.prod (B i)) (fun x => (x.1,x.2 i)) :=
  fun _ _ _ h => ⟨h.1,h.2 i⟩

variable {s : Finset J} {i : J}

theorem combine_swap (hi : i ∉ s) :
    (((combine R s).left (fun _ => B i)).comap (B:=fun _ =>
      (A.prod (Env.pi B)).prod (B i)) (fun _ => exchange i)) =
      (combine R s).left (fun _ => B i) := by
  let h := (exchange_iso A B i).local
  have h' : ((A.prod (Env.pi B)).prod (B i)).Local (A.prod (Env.pi B))
      (fun z => ((exchange i) z).1) := Env.local_fst.comp h
  unfold Read.left combine
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => h),
    Read.comap_finset_sup (.of_forall fun _ => h'),
    Read.comap_finset_sup (.of_forall fun _ => Env.local_fst)]
  refine Finset.sup_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  rw [Read.comap_comap (.of_forall fun _ => local_select A B j)
      (.of_forall fun _ => h'),
    Read.comap_comap (.of_forall fun _ => local_select A B j)
      (.of_forall fun _ => Env.local_fst)]
  simp [exchange,hji]

#print axioms combine_swap
end ErdosWoods.Comparison.Orders.Tree.Shadow
