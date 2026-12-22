import OAI.NumberTheory.Beal.NeutralSubstitution

/-!
# Filtered auxiliary forms of arbitrary finite rank

This develops the higher rank version of the row argument in
`OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization`. A single
clearing denominator is used per form. Bounds at a place are imposed
on coordinates in the local flag basis, and can differ on every row.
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

/-- An integral presentation of one form. -/
structure Form (K : Type) [Field K] (r : Type) where
  den : 𝓞 K
  ne : den ≠ 0
  num : r → 𝓞 K

namespace Form
def value (f : Form K r) (i : r) : K := f.num i / (f.den : K)

omit [NumberField K] [Fintype r] in
theorem spec (f : Form K r) (i : r) : (f.num i : K) = f.den * f.value i := by
  have h : (f.den : K) ≠ 0 := by exact_mod_cast f.ne
  exact (mul_div_cancel₀ _ h).symm

theorem present (x : r → K) : ∃ f : Form K r, f.value = x := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  let f : Form K r := ⟨d,nonZeroDivisors.coe_ne_zero _,n⟩
  have h : (f.den : K) ≠ 0 := by exact_mod_cast f.ne
  refine ⟨f,funext fun i => (div_eq_iff h).mpr ?_⟩
  rw [mul_comm]
  exact hn i

omit [NumberField K] in
theorem clear (f : Form K r) (y : r → 𝓞 K) :
    ((∑ i, f.num i * y i : 𝓞 K) : K) = f.den * ∑ i, f.value i * (y i : K) := by
  simp only [map_sum,map_mul,Finset.mul_sum,← mul_assoc,f.spec]

def reads (f : Form K r) (W : World L.series) (c : Cut) (D : Band) (t : ℝ)
    (y : r → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv f.den)))
    (fun j ω => ∑ i, f.num i * y i j ω)

variable [L.WindowLaws]
variable {f : Form K r} {y : r → W.Val (fun _ => 𝓞 K)}

theorem combine {s : Type} [Fintype s] (a : s → K)
    (x : s → W.Val (fun _ => 𝓞 K)) (g : s → ℝ → ℝ)
    (hg : ∀ i, Profile.Window 0 (g i))
    (hx : ∀ i, L.RealizesProfile W c (g i) (x i))
    (he : ∀ j ω, ∑ k, f.value k * (y k j ω : K) = ∑ i, a i * (x i j ω : K))
    (hd : ∀ i, a i ≠ 0 → ∀ u ∈ D, t*u + κ*log (v.abv (a i)) ≤ g i u * u) :
    f.reads W c D t y := by
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ
    (fun i => (f.den : K) * a i) (fun i _ => hx i) ?_
    (fun i _ => (hg i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
  intro i _ hi u hu ht
  obtain ⟨hne,hne'⟩ := mul_ne_zero_iff.mp hi
  by_cases h : u ∈ D
  · rw [D.lid_of_mem _ _ _ h] at ht ⊢
    rw [max_eq_right ((lt_max_iff.mp ht).resolve_left (lt_irrefl _)).le,
      map_mul,log_mul (v.abv.pos hne).ne' (v.abv.pos hne').ne']
    field_simp
    linarith only [hd i hne' u h]
  exact False.elim ((D.lid_of_notMem _ _ _ h).not_gt ht)

theorem tap (σ : Gal(K/ℚ)) (hy : ∀ i, W.HasTapMod c t 0 (y i))
    (h : κ = 0 ∨ ∀ i, v.abv (f.value i) ≤ 1) :
    f.reads W c D t (σ • y) := by
  refine combine f.value _ (fun _ => D.up 0 t) (fun _ => D.window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact
      (NeutralSubstitution.tapped_conj σ (hy i)) _) (fun _ _ => rfl) ?_
  intro i _ u hu
  rw [D.up_of_mem _ _ hu]
  have hb : κ * log (v.abv (f.value i)) ≤ 0 := by
    rcases h with he|he
    · simp [he]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (he i))
  exact (add_le_of_nonpos_right hb).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hu.1))

end Form
#print axioms Form.present
#print axioms Form.combine
#print axioms Form.tap
end ErdosWoods.Comparison.Orders.Discount
