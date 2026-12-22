import SpectralBlockChange
import SpectralBatchSplit
import SpectralRecoverBoth

/-!
# Separate the two sets of signals in a joint packet reading
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

variable {χ : Type} [DecidableEq R] (T : PanelTime K s χ)
    (B₁ : PacketBatch K m dir χ (slices p α × (R ⊕ R)))
    (e : R ⊕ R ≃ R ⊕ R)
    (F₁ : Matrix (R ⊕ R) (R ⊕ R) (𝓞 K)) (a₁ : R ⊕ R → ℝ)

def arrange (p : Fin n) (α : Type) (e : R ⊕ R ≃ R ⊕ R) :
    (slices p α × R) ⊕ (slices p α × R) ≃ slices p α × (R ⊕ R) :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) e)

omit [Nonempty α] [Nonempty m] in
theorem joined_signal (i : slices p α) (k₀ : m) (j : R ⊕ R) :
    D.signal p B₁.waves i k₀ j =
      joinRows e (D.signal p (B₁.left (arrange p α e)).waves)
        (D.signal p (B₁.right (arrange p α e)).waves) i k₀ j ∘
        B₁.split (arrange p α e) := by
  funext v
  obtain ⟨j|j,rfl⟩ := e.surjective j
  · simp only [Function.comp_apply,joinRows,Equiv.symm_apply_apply,Sum.elim_inl,fromLeft,
      signal_apply]
    refine sum_congr rfl fun b _ => congrArg (_ * ·) ?_
    exact (B₁.project_waves (fun i => arrange p α e (.inl i)) v k₀ (b,j)).symm
  · simp only [Function.comp_apply,joinRows,Equiv.symm_apply_apply,Sum.elim_inr,fromRight,
      signal_apply]
    refine sum_congr rfl fun b _ => congrArg (_ * ·) ?_
    exact (B₁.project_waves (fun i => arrange p α e (.inr i)) v k₀ (b,j)).symm

omit [Nonempty α] [Nonempty m] in
theorem joined_form (i : slices p α) (k₀ : m) (j : R ⊕ R) :
    applyRows F₁ (D.signal p B₁.waves i k₀) j =
      applyRows F₁ (joinRows e (D.signal p (B₁.left (arrange p α e)).waves)
        (D.signal p (B₁.right (arrange p α e)).waves) i k₀) j ∘
        B₁.split (arrange p α e) := by
  funext v
  simp only [Function.comp_apply,applyRows,Finset.sum_apply,Pi.smul_apply,
    D.joined_signal p B₁ e]


omit [Nonempty α] [Nonempty m] in
theorem joint_price [Profiles] (z : ℝ) (ℓ : ℕ) :
    let f := arrange p α e
    let U := B₁.left f
    let W := B₁.right f
    G.C.cost (B₁.assayAt T ℓ (D.runMatrix p F₁) (D.runDepth p z a₁)) =
      G.C.cost (outbound (join_typed (D.signal_typed p U.typed)
        (D.signal_typed p W.typed) e) F₁ (separate (U.prior T ℓ) (W.prior T ℓ))
        (D.initial p z) a₁) := by
  intro f U W
  rw [←G.C_transfer.cost_iso (B₁.split_iso f),PacketBatch.assayAt,D.bill_posts,
    outbound,map_add,B₁.prior_split _ _ f]
  apply congrArg _
  apply congrArg (_ + ·)
  exact posts_pull _ _ (B₁.split_iso f).local (D.joined_form p B₁ e F₁)

omit [Nonempty α] [Nonempty m] in
theorem joint_prime [Profiles] (z : ℝ) (ℓ : ℕ) :
    let f := arrange p α e
    G.C.cost (D.prime p B₁ T z ℓ) =
      G.C.cost (D.prime p (B₁.left f) T z ℓ) + G.C.cost (D.prime p (B₁.right f) T z ℓ) := by
  intro f
  rw [←G.C_transfer.cost_prod,←G.C_transfer.cost_iso (B₁.split_iso f)]
  apply congrArg _
  let hx := D.signal_typed p (B₁.left f).typed
  let hy := D.signal_typed p (B₁.right f).typed
  change primeTest _ (B₁.prior T ℓ) (D.initial p z) =
    (separate (primeTest hx _ _) (primeTest hy _ _)).pull (B₁.split_iso f).local
  rw [←prime_separate hx hy e,primeTest,primeTest,map_add,B₁.prior_split _ _ f]
  exact congrArg (_ + ·) (posts_pull _ _ (B₁.split_iso f).local (D.joined_signal p B₁ e))

#print axioms joint_price
#print axioms joint_prime

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
