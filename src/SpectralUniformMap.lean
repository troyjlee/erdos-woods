import OrdersLeafSource

/-!
# Uniform sampling through projections of product alphabets
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open Finset
open scoped BigOperators Classical
variable {X Y Z : Type}

def UniformMap (f : X → Y) : Prop :=
  ∃ (T : Type) (_ : Finite T) (_ : Nonempty T) (e : X ≃ Y × T), ∀ x, (e x).1 = f x

namespace UniformMap
variable {f : X → Y} {g : Y → Z}

theorem average [Fintype X] [Fintype Y] (h : UniformMap f) (a : Y → ℝ) :
    (𝔼 x, a (f x)) = 𝔼 y, a y := by
  obtain ⟨T,ht,hn,e,he⟩ := h
  let := Fintype.ofFinite T
  rw [Fintype.expect_equiv e (fun x => a (f x)) (fun y => a y.1) (fun x => by rw [he])]
  rw [←univ_product_univ]
  exact (expect_product' _ _ (fun y (_ : T) => a y)).trans
    (expect_congr rfl fun i _ => Fintype.expect_const _)

theorem fst [Finite Y] [Nonempty Y] : UniformMap (Prod.fst : X × Y → X) :=
  ⟨Y,inferInstance,inferInstance,Equiv.refl _,fun _ => rfl⟩

theorem snd [Finite X] [Nonempty X] : UniformMap (Prod.snd : X × Y → Y) :=
  ⟨X,inferInstance,inferInstance,Equiv.prodComm _ _,fun _ => rfl⟩

theorem equiv (e : X ≃ Y) : UniformMap e :=
  ⟨Unit,inferInstance,inferInstance,e.trans (Equiv.prodPUnit Y).symm,fun _ => rfl⟩

theorem comp (hg : UniformMap g) (hf : UniformMap f) : UniformMap (g ∘ f) := by
  obtain ⟨T,ht,nt,e,he⟩ := hf
  obtain ⟨S,hs,ns,d,hd⟩ := hg
  exact ⟨S × T,inferInstance,inferInstance,
    e.trans ((Equiv.prodCongr d (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _)),
    fun x => (hd _).trans (congrArg _ (he x))⟩

theorem coord {ι : Type} [Finite ι] (β : ι → Type) [∀ i, Finite (β i)]
    [∀ i, Nonempty (β i)] (j : ι) : UniformMap (fun x : ∀ i, β i => x j) :=
  ⟨_,inferInstance,inferInstance,Equiv.piSplitAt j β,fun _ => rfl⟩

theorem column {ι : Type} [Finite ι] {J : Type} [Finite J] (β : ι → J → Type)
    [∀ i j, Finite (β i j)] [∀ i j, Nonempty (β i j)] (j : J) :
    UniformMap (fun x : ∀ i j, β i j => fun i => x i j) :=
  (coord (fun j => ∀ i, β i j) j).comp (equiv (Equiv.piComm β))

#print axioms column
#print axioms average
end UniformMap
end ErdosWoods.Comparison.Orders.Tree
