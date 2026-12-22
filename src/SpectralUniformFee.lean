import SpectralGaugeThreshold

/-!
# Uniform packet calibration and the full coefficient of the tolerance
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

open Radicals.Active
variable {α : Type} [Fintype α] (W : α → ℝ) (h : α → R.shape.Leaf → ℝ)
    (ξ δ : ℝ)

theorem uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {J : Type} (e : ℝ) (Z : J → P.Packets → R.shape.Leaf → ℝ),
      0 ≤ e → (∀ j i l, M ≤ Z j i l) → (∀ j i l, e * Z j i l ≤ M⁻¹) →
        P.Calibrated R Z e δ := by
  have h := eventually_all.mpr fun i : P.Packets => eventually_all.mpr fun l : R.shape.Leaf =>
    thresholds (P.allocation R i l) l r hd
  obtain ⟨M,hM,hf⟩ := ((eventually_ge_atTop 1).and h).exists
  exact ⟨M,hM,by
    intro J e Z he hZ hz j i l
    exact hf i l _ _ he (hZ j i l) (hz j i l)⟩

def exposure (i : P.plan.In) :=
  ∑ l, boardMass F (Function.curry (R.leaf (P.packet i) l)) / R.shape.share l

def penalty (δ : ℝ) := P.slack R δ + ∑ i, P.exposure R i * δ

omit [Fintype α] in
theorem history_delta (i : P.plan.In) (a : α) :
    P.historyFee R h ξ i a = P.historyFee R h 0 i a + P.exposure R i * ξ := by
  rw [historyFee,historyFee,exposure,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun l _ => by unfold Radicals.Active.remainder; ring

theorem history_price :
    P.historyTotal R h ξ = P.historyTotal R h 0 +
      (Fintype.card α:ℝ) * (∑ i, P.exposure R i * ξ) := by
  simp only [historyTotal,fun i a => P.history_delta R h ξ i a,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul]

theorem small_penalty {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ P.penalty R δ ≤ ε := by
  have hc : Continuous (P.penalty R) := by
    unfold penalty slack tolerance
    fun_prop
  have h₀ : P.penalty R 0 = 0 := by simp [penalty,slack,tolerance]
  have h := (hc.tendsto 0).eventually_le_const (h₀.trans_lt he)
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hs.and (h.filter_mono nhdsWithin_le_nhds)).exists

#print axioms uniform
#print axioms small_penalty

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
