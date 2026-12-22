import OrdersRelabel

/-!
# Realization of packets over shared base alphabets

An implementation includes its model-uniform shadow guarantee. The
joint implementation below allows arbitrary local inputs to the
individual packets. No independence of these inputs is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

structure Implementation (z : Raw K b A q) where
  D : Type
  [finite : Finite D]
  [present : Nonempty D]
  B : Env D
  C : Circuit K b (A.prod B) q
  matrix : s.Leaf → b → b → 𝓞 K
  table : b → b → b → 𝓞 K
  loss : ℝ → ℝ
  uses : (z.pull (Env.local_fst (B:=B))).Uses matrix C
  same : C.SameTable table
  auxiliary : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {H : ℝ}, 0 ≤ H →
    ∃ p : ℝ, Shadow.Transparent A B ((C.background H).read L) p (loss H)

attribute [instance] Implementation.finite Implementation.present

variable {z : Raw K b A q}
  {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
  {m₀ : b → b → b → 𝓞 K} {M : s.Leaf → b → b → 𝓞 K}
  {R ℓ bound : ℝ}

def implement {C : Circuit K b (A.prod E) q}
    (h : Circuit.Prepared C (z.inputs M) β m₀ R ℓ bound) : Implementation z where
  D := Y
  B := E
  C := C
  matrix := M
  table := m₀
  loss H := Circuit.gates s * Circuit.tariff b d H R ℓ
  same := h.table
  uses := by
    intro j i
    funext w
    rw [h.terminals]
    simp [Raw.inputs,Raw.pull]
  auxiliary := fun L _ hH => h.uniform L hH

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q} (C : ∀ i, Implementation (x i))
  {f : ∀ i, X → U i} (hf : ∀ i, A.Local (G i) (f i))

def shadow := Env.pi fun i => (C i).B

def combined (i : α) : Circuit K b (A.prod (shadow C)) q :=
  (C i).C.pull (projection (B:=fun i => (C i).B) hf i)

def base (H : ℝ) : Test K (A.prod (shadow C)) :=
  ∑ i, (combined C hf i).background H

omit [Finite X] [Nonempty X] in
theorem combines (i : α) :
    (((x i).pull (hf i)).pull (Env.local_fst (B:=shadow C))).Uses
      (C i).matrix (combined C hf i) :=
  (C i).uses.pull (projection (B:=fun i => (C i).B) hf i)

omit [Finite X] [Nonempty X] in
theorem combined_table (i : α) : (combined C hf i).SameTable (C i).table :=
  (C i).same.pull _

theorem combine_auxiliary (L : ScaledModel v κ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ p : ℝ, Transparent A (shadow C) ((base C hf H).read L) p (∑ i, (C i).loss H) := by
  have ht : base C hf H = together hf (fun i => (C i).C.background H) := by
    rw [base,together]
    exact Finset.sum_congr rfl fun i _ => Circuit.background_pull _ _
  rw [ht]
  exact together_transparent hf _ L fun i => (C i).auxiliary L hH

#print axioms combine_auxiliary
end Implementation
end ErdosWoods.Comparison.Orders.Tree
