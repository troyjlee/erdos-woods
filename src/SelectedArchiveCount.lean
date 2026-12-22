import SelectedArchiveOffer
import OrdersClockRange
import OrdersSyndetic

/-! # The size and support of the remote price sum -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {w₀ : Size} {F₀ : Discount.Layout w₀} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k F₀.Piece}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions F₀.mesh A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face F₀.mesh A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q F₀.mesh A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

open ErdosWoods.Comparison.Orders.Radicals
variable (J : R → s.Leaf → Board K F₀ → ℕ)
  (ρ : Gal(K/ℚ)) (t : ℝ)

theorem issued_length (a : V.Index n c) :
    (V.scheme.band a).len ≤ V.clock.level (Fin.last k) := by
  obtain ⟨i,j,τ,x⟩ := a
  have h := (V.tape j τ).total
  have small (u : F₀.Piece) : (F₀.mesh.band u).len ≤ V.clock.level (Fin.last k) := by
    refine le_trans ?_ h
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun x _ =>
      (((V.tape j τ).base x).len_pos).le)
    rw [←F₀.mesh.length]
    exact single_le_sum (f:=fun u => (F₀.mesh.band u).len)
      (fun _ _ => (Band.len_pos _).le) (mem_univ u)
  rcases x with x|x|x
  · exact small x.2
  · exact small x
  refine le_trans ?_ h
  exact le_add_of_nonneg_of_le F₀.mesh.pos.le
    (single_le_sum (f:=fun x => ((V.tape j τ).base x).len)
      (fun _ _ => (Band.len_pos _).le) (mem_univ x))

theorem size_bound :
    issueSize (n:=n) (c:=c) V ε ≤
      Fintype.card (V.Index n c)*(V.clock.level (Fin.last k) + 2*ε + 1) := by
  unfold issueSize
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum fun a _ => by linarith [issued_length V a]


open Selected
theorem exclusive (S : Finset ℕ) :
    ∃ L : ℝ, ∀ v : FinPlace K, L ≤ (v.resPrime.val:ℝ) →
      v.abv (discr K) = 1 ∧ v ∉ points K S := by
  obtain ⟨B,hB⟩ := (((eventually_cofinite.mp (NeutralSubstitution.discr_unit (K:=K))).union
    (points K S).finite_toSet).image (fun v => (v.resPrime.val:ℝ))).bddAbove
  refine ⟨B+1,fun v hv => ⟨?_,?_⟩⟩
  · exact of_not_not fun hd => (lt_add_one B).not_ge (hv.trans (hB ⟨v,Or.inl hd,rfl⟩))
  · exact fun he => (lt_add_one B).not_ge (hv.trans (hB ⟨v,Or.inr he,rfl⟩))

#print axioms exclusive
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
