module

public import Grid.Comparison.SixSum
import Mathlib.Tactic.Linarith

/-!
# From the six spectral inequalities to the integer tables

A witness chooses a calibration, three row weights, and a common table
of prices. It is checked independently of the start y. These checks
allow any upward slack in the local tables.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real

structure Witness where
  C : Calibration
  w : Weights
  prices : Charges

namespace Witness

def exceptional (s : Witness) (p : ℕ) : Prop :=
  ∀ b ∈ List.range 6, ∀ i ∈ List.range 4, ¬(p = 3 ∧ i = 3 ∧ b = 0) →
    s.w.apply (s.C.adjusted p (pattern p i (bottom p b))) ≤ s.prices.small p i b

def ordinary (s : Witness) (t : ℕ) : Prop :=
  ∀ e ∈ List.range (t+1), ∀ i ∈ List.range 4, s.w.ordinary s.C i e ≤ s.prices.large i e

def Fits (s : Witness) (L : ℕ) (b : Band) : Prop :=
  3 * 2^41 ≤ L ∧ 3 * 2^s.C.cut ≤ L ∧ 0 < b.depth ∧
  b.price.height ≤ s.C.height * s.w.degree ∧
  s.C.cost * s.w.total + s.C.refund * s.w.peak ≤ s.prices.base ∧
  s.C.Decreasing ∧ s.exceptional 2 ∧ s.exceptional 3 ∧ s.ordinary b.depth ∧
  s.prices.Accepted b.price b.depth

instance (s : Witness) (L : ℕ) (b : Band) : Decidable (s.Fits L b) := by
  unfold Fits exceptional ordinary
  infer_instance

variable {s : Witness} {p i e t y L : ℕ} {b : Band}

theorem exceptional.le (table : s.exceptional p) (hp : p = 2 ∨ p = 3)
    (h : AtSite y p i e) :
    s.w.apply (s.C.adjusted p (vals y p)) ≤ s.prices.small p i (Charges.bin p e) := by
  obtain ⟨hb,valid,_⟩ := bottom_spec h.1
  have f := table _ (List.mem_range.mpr hb) _ (List.mem_range.mpr h.1.1) valid
  have a : s.C.adjusted p (vals y p) = s.C.adjusted p (pattern p i e) := by
    funext j
    have h₀ : vals y p 0 = pattern p i e 0 := h.2 0 (by decide)
    rw [Calibration.adjusted, Calibration.adjusted, places_congr (u:=vals y p) (p:=p) h.2 j]
    simp only [removed,h₀]
  rw [a]
  exact (bin_bound s.C s.w h.1 hp).trans f

theorem ordinary.le (table : s.ordinary t) (dec : s.C.Decreasing) (ht : 0 < t)
    (hy : 0 < y) (hp : p ∈ support y) (hl : 5 ≤ p) :
    (s.w.apply (s.C.adjusted p (vals y p)) : ℝ) ≤ s.prices.largeSum t y p := by
  obtain ⟨i,hi,he,others,loc⟩ := large_exponents hy hp hl
  have a : s.C.adjusted p (vals y p) = s.C.adjusted p (single i (vals y p i)) := by
    funext j
    rw [Calibration.adjusted, Calibration.adjusted,
      ← j.exponents hy (Nat.prime_of_mem_primeFactors hp), loc]
    simp [removed,show p ≠ 3 by omega]
  rw [a,s.w.ordinary_eq s.C hi hl]
  have f := table _ (List.mem_range.mpr (by omega : min (vals y p i) t < t+1))
    _ (List.mem_range.mpr hi)
  have anti := s.w.ordinary_anti dec (by omega : 0 < min (vals y p i) t)
    (min_le_left ..) i
  unfold Charges.largeSum
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact Nat.cast_le.mpr (anti.trans f)
  intro j hj hne
  have zero : (y+j).factorization p = 0 := others j (mem_range.mp hj) hne
  simp [zero,Charges.large]

theorem Fits.ready (fit : s.Fits L b) (low : L ≤ y) : Row.Ready y s.C.cut :=
  ⟨fit.1.trans low,fit.2.1.trans low⟩

theorem Fits.weighted (fit : s.Fits L b) (low : L ≤ y) (h : s.C.Six y) :
    s.prices.Weighted b.price b.depth y := by
  intro i e j f h₂ h₃
  have hy := (fit.ready low).positive
  obtain ⟨_,_,ht,coeff,base,dec,two,three,big,_⟩ := fit
  have aa : (b.price.height : ℝ) ≤ s.C.height * (s.w.degree:ℝ) := by exact_mod_cast coeff
  have bb : (s.C.cost:ℝ) * s.w.total + s.C.refund * s.w.peak ≤ s.prices.base := by exact_mod_cast base
  let a : ℝ := s.prices.small 2 i (Charges.bin 2 e)
  let z : ℝ := s.prices.small 3 j (Charges.bin 3 f)
  let v := s.prices.big b.depth y
  have bound (p : ℕ) (hp : p ∈ support y) :
      (s.w.apply (s.C.adjusted p (vals y p)) : ℝ) ≤
        v p + (if p = 2 then a else 0) + (if p = 3 then z else 0) := by
    have cases : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have pr := Nat.prime_of_mem_primeFactors hp
      have := pr.two_le
      have ne : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
      omega
    rcases cases with rfl | rfl | hl
    · simpa [v,a,Charges.big] using
        (Nat.cast_le (α:=ℝ)).mpr (two.le (Or.inl rfl) h₂)
    · simpa [v,z,Charges.big] using
        (Nat.cast_le (α:=ℝ)).mpr (three.le (Or.inr rfl) h₃)
    simpa [v,Charges.big,hl,show p ≠ 2 by omega,show p ≠ 3 by omega] using
      (big.le dec ht hy hp hl)
  have sums := sum_le_sum (s:=support y) (fun p hp => mul_le_mul_of_nonneg_right (bound p hp)
    (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le : (1:ℝ) ≤ p)))
  have mem₂ : 2 ∈ support y := small_mem hy Nat.prime_two h₂
  have mem₃ : 3 ∈ support y := small_mem hy Nat.prime_three h₃
  rw [show (∑ p ∈ support y, (v p + (if p = 2 then a else 0) + (if p = 3 then z else 0)) * log p)
      = (∑ p ∈ support y, v p * log p) + a * log 2 + z * log 3 by
    simp [add_mul,sum_add_distrib,ite_mul,mem₂,mem₃]] at sums
  have r := s.w.weighted hy h
  have scaled := mul_le_mul_of_nonneg_right aa (log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ y))
  change b.price.height * log y ≤ (s.prices.base:ℝ) + a * log 2 + z * log 3 +
    ∑ p ∈ support y, v p * log p
  linarith only [r,scaled,sums,bb]

#print axioms Fits.weighted
end Witness
end ErdosWoods.Comparison.Four.Spectral
