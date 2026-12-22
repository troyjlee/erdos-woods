import SelectedArchiveRegister
/-! # The current-marker list is determined by the symbol at the active level -/

set_option autoImplicit false
set_option maxHeartbeats 800000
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

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

variable {M₀ : Type} [AddCommMonoid M₀]

theorem sum_cells (a : Fin (k+1)) (f : V.Index n c → M₀) :
    (∑ l, ∑ τ, ∑ i ∈ A l τ a, f (V.core p b l τ i)) =
      ∑ j ∈ current p b V a, f j := by
  simp_rw [sum_sigma']
  refine sum_bij (fun z _ => V.core p b z.1 z.2.1 z.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,_,_,_,rfl,(mem_sigma.mp (mem_sigma.mp hx).2).2⟩
  · rintro ⟨l,τ,i⟩ _ ⟨l',τ',i'⟩ _ he
    have he₁ : l = l' := congrArg (fun z : V.Index n c => z.2.1) he
    subst l'
    have he₂ : τ = τ' := congrArg (fun z : V.Index n c => z.2.2.1) he
    subst τ'
    have he₃ : i = i' := by simpa [core] using he
    subst i'
    rfl
  · intro x hx
    obtain ⟨l,τ,i,rfl,hi⟩ := (mem_filter.mp hx).2
    exact ⟨⟨l,τ,i⟩,mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩

variable {X : Type} {A₁ : Env X} (z : slices p α × R → Raw K m A₁ dir)

omit [Nonempty m] in
theorem current_lines (t : ℝ) :
    lines z ((D.registry p b V β r).family V.scheme Z.timeAt hh) (D.past p b V β r)ᶜ t =
      ∑ i, ∑ l, ∑ τ, ∑ a ∈ A l τ (symbol (r i.2)),
        (z i).line l τ (Circuit.markerBand
          ((M.band a).scale (exp (Z.cand p b)) (exp_pos _)) l hh) t := by
  let f := fun i j => (z i).line (V.scheme.leaf j) (V.scheme.label j)
    (V.scheme.physical Z.timeAt hh j) t
  refine (D.sum_current p b V β r f).trans (sum_congr rfl fun i _ => ?_)
  exact (sum_cells p b V _ (f i)).symm

#print axioms current_lines
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
