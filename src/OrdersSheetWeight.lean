import OrdersSheetStability

/-!
# Integral flags with exactly the prescribed line

The scalar in front of a flag does not affect the strict short-row
criterion. At weight zero the choice of line is irrelevant.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
open Jets
variable {t₀ : ℚ} (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ))
namespace Sheet
variable (Y : Sheet K ι)
variable (f : Flags K)

structure Realizes (Y : Sheet K ι) (r₀ : Radicals t₀ K) (f : Flags K) (u : ℝ) : Prop where
  shift : ∀ v ∈ f.places, Y.shift v = u * f.weight v / 2
  line : ∀ v ∈ f.places, 0 < f.weight v → ∀ x,
    aligned x (fun j => (Y.basis v 0 j : K)) ↔
      aligned x (ErdosWoods.Comparison.Orders.flag r₀.z (f.root v))

variable {Y r₀ f} {u : ℝ}

omit [Fintype ι] in
theorem Realizes.margin (h : Y.Realizes r₀ f u) (x : Row K) :
    Y.margin f.places x = u * (f.total / 2 - f.part r₀.z x) := by
  rw [Sheet.margin,Flags.total,Flags.part,Finset.sum_filter,Finset.sum_div,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h.shift v hv]
  rcases (f.nonneg _ hv).eq_or_lt with e|e
  · simp [←e]
  · simp only [h.line v hv e x]
    split <;> ring

theorem Realizes.useful (h : Y.Realizes r₀ f u)
    (hm : 0 < Y.mass Y.main) (hu : 0 < u)
    {B : ℝ} (hc : ∀ x : Row K, x ≠ 0 → f.part r₀.z x ≤ B)
    (hs : Y.mass Y.main / 4 < u * (f.total / 2 - B)) :
    Y.Useful f.places := by
  refine ⟨hm,_,hs,fun x hx => ?_⟩
  rw [h.margin]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hc x hx) _) hu.le

theorem Realizes.schedule [IsGalois ℚ K] (h : Y.Realizes r₀ f u)
    {n : ℕ} (hn : 0 < n) (hm : 0 < Y.mass Y.main) (hu : 0 < u)
    {B : ℝ} (hc : ∀ x : Row K, x ≠ 0 → f.part r₀.z x ≤ B)
    (hs : Y.mass Y.main / 4 < u * (f.total / 2 - B)) :
    Schedule f.places (Y.flag n) (Y.poles r₀ n) σ (Y.gain n) :=
  Y.schedule r₀ σ _ hn (h.useful hm hu hc hs)

end Sheet

theorem strict_margin {d W M : ℝ} (large : 28 ≤ d)
    (flags : (d - 0.01 - 3 * log 2 - 3/2 * log 3) / 6 ≤ W)
    (cert : 0.01 + 5 * log 2 + 3/2 * log 3 + 3*M < 28 * 5/6) :
    M/4 < W/2 - (d/12 + log 2)/6 := by
  linarith only [large,flags,cert]

#print axioms Sheet.Realizes.schedule
#print axioms strict_margin
end ErdosWoods.Comparison.Orders.Discount
