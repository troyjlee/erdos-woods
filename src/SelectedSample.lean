import SelectedJoin
import SelectedReadTotal

/-!
# Rational samples on a fine clean division

Add a uniform grid to the prescribed cuts. Every pair of points of
a half-open piece then lies within one grid step, so one can use a
single rational displacement throughout that piece.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset Real
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical


def discounted (s : Size) (p : Nat.Primes) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) (u : ℝ) :=
  ∑ i ∈ range 10, ∑ b : Bool, readAt s p b i u F G / (p.val:ℝ)^i

theorem discounted_total (s : Size) (p : Nat.Primes) (F : Slot → ℝ → ℝ) (G : ℝ → ℝ)
    (h : s.Integrable F G) :
    Total (base p).lo (base p).hi (discounted s p F G) (s.layers F G) :=
  readAt_total s p F G h

def sample (I : Band) : ℚ := (exists_rat_btwn I.lt).choose

theorem sample_inside (I : Band) : I.lo < (sample I:ℝ) ∧ (sample I:ℝ) < I.hi :=
  (exists_rat_btwn I.lt).choose_spec

theorem sample_mem (I : Band) : (sample I:ℝ) ∈ I :=
  ⟨(sample_inside I).1.le,(sample_inside I).2⟩

theorem sample_pos (I : Band) : 0 < (sample I:ℝ) := I.mem_pos (sample_mem I)

variable {B I : Band} {C : Finset ℝ} {s : Size} {p : Nat.Primes}
  {extra : Finset ℝ} {δ : ℝ}

def Division.estimate (R : Division B C) (f : ℝ → ℝ) :=
  ∑ I ∈ R.parts, I.width * f (sample I)

def Division.Fine (R : Division B C) (δ : ℝ) : Prop :=
  ∀ I ∈ R.parts, ∀ u ∈ I, ∀ v ∈ I, |u-v| ≤ δ

def sampleCuts (p : Nat.Primes) (extra : Finset ℝ) (δ : ℝ) : Finset ℝ :=
  extra ∪ (range (⌊(p.val:ℝ)/δ⌋₊ + 1)).image (fun n : ℕ => (n:ℝ)*δ)

theorem extra_subset (p : Nat.Primes) (extra : Finset ℝ) (δ : ℝ) :
    extra ⊆ sampleCuts p extra δ := subset_union_left

def sampled (s : Size) (p : Nat.Primes) (extra : Finset ℝ) (δ : ℝ) :=
  panels s p (sampleCuts p extra δ)

theorem sampled_one (hI : I ∈ (sampled s p extra δ).parts) : 1 ≤ (sample I:ℝ) :=
  ((sampled s p extra δ).under I hI (sample_mem I)).1

theorem sampled_fine (s : Size) (p : Nat.Primes) (extra : Finset ℝ) (hδ : 0 < δ) :
    (sampled s p extra δ).Fine δ := by
  intro I hI u hu v hv
  let R := sampled s p extra δ
  have spread {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : x - y ≤ δ := by
    let n := ⌊x/δ⌋₊
    have le : n ≤ ⌊(p.val:ℝ)/δ⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (R.under I hI hx).2.le hδ.le)
    have hc : (n:ℝ)*δ ∈ cuts s p (sampleCuts p extra δ) :=
      mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le))))
    have h₁ : (n:ℝ)*δ ≤ x := (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (I.mem_pos hx).le hδ.le))
    have h₂ : x < ((n:ℝ)+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have h₃ : (n:ℝ)*δ ≤ y := ((R.clean I hI).test hx hy hc).mp h₁
    linarith
  exact abs_sub_le_iff.mpr ⟨spread hu hv,spread hv hu⟩

theorem Division.Fine.ratio {R : Division B C} (h : R.Fine δ)
    (hb : 1 ≤ B.lo) (hI : I ∈ R.parts) :
    (sample I:ℝ) / I.lo ≤ 1 + δ := by
  have he := h I hI _ (sample_mem I) _ I.lo_mem
  have h₀ := (abs_nonneg _).trans he
  have hh := hb.trans (Band.le_iff.mp (R.under I hI)).1
  rw [div_le_iff₀ I.pos]
  nlinarith [(le_abs_self _).trans he]

theorem sampled_ratio (hδ : 0 < δ) (hI : I ∈ (sampled s p extra δ).parts) :
    (sample I:ℝ)/I.lo ≤ 1+δ :=
  (sampled_fine s p extra hδ).ratio le_rfl hI

end ErdosWoods.Comparison.Orders.Haar
