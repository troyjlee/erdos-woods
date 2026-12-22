import OrdersPoles

/-!
# Auxiliary rows with several independent denominator directions

At one resonant place a row may have a different pole order on each
source form. The realization on that row follows by expanding it into
the integral coordinates and the supplied resonant forms.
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
open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable [IsGalois ℚ K]

variable {σ : Gal(K/ℚ)} {f : Form K r} {δ : ℝ} {P₀ : Set (Pole K r)}

inductive Expansion (P₀ : Set (Pole K r)) (v : FinPlace K) (σ : Gal(K/ℚ))
    (D : Band) (f : Form K r) : Prop where
  | sum {s : Type} [Fintype s] (p : s → Pole K r) (hp : ∀ i, p i ∈ P₀)
      (active : ∀ i, (p i).Resonates v σ D)
      (a : s → K) (unit : r → K)
      (small : ∀ i, v.abv (unit i) ≤ 1)
      (bounds : ∀ i, a i ≠ 0 → log (v.abv (a i)) ≤ (p i).amount v)
      (expression : ∀ k, f.value k = unit k + ∑ i, a i * σ ((p i).row k)) :
      Expansion P₀ v σ D f

omit [Fintype r] [IsGalois ℚ K] in
theorem Expansion.integral (h : ∀ k, v.abv (f.value k) ≤ 1) :
    Expansion P₀ v σ D f := by
  exact .sum (s:=Empty) Empty.elim (fun i => i.elim) (fun i => i.elim)
    Empty.elim f.value h (fun i => i.elim) (by simp)

variable [Profiles]

theorem Expansion.read (h : Expansion P₀ v σ D f)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hd : 0 ≤ δ) (he : ∀ p ∈ P₀, p.Resonates v σ D → ∀ z ∈ D, p.amount v / z ≤ δ)
    {y : r → W.Val (fun _ => 𝓞 K)} (hy : ∀ i, W.HasTapMod c t 0 (y i))
    (hx : ∀ p ∈ P₀, p.Resonates v σ D →
      Sends L W c p.label (p.band.scale κ hk) p.order (t + δ) (p.stream y)) :
    f.reads W c (D.scale κ hk) t (σ • y) := by
  cases h with
  | @sum s _ p hp active a unit small bounds expression =>
    let g (i : s) := (D.scale κ hk).lid 0 t (κ * (p i).amount v)
    let x (i : s) := σ • ((p i).stream y)
    refine Form.combine (s:=s ⊕ r) (Sum.elim a unit) (Sum.elim x (σ • y))
      (Sum.elim g (fun _ => (D.scale κ hk).up 0 t)) ?_ ?_ ?_ ?_
    · rintro (i|j)
      · exact Band.window_lid ..
      exact Band.window_up ..
    · rintro (i|j)
      · exact Pole.harvest hk hu ht hd (active i) (he _ (hp i) (active i)) hy
          (hx _ (hp i) (active i))
      exact ScaledModel.RealizesProfile.up_of_exact (NeutralSubstitution.tapped_conj σ (hy j)) _
    · intro j ω
      rw [Fintype.sum_sum_type]
      change ∑ k, f.value k * σ (y k j ω) =
        ∑ i, a i * σ ((∑ k, (p i).row k * y k j ω : 𝓞 K) : K) +
        ∑ k, unit k * σ (y k j ω)
      simp only [expression,add_mul,Finset.sum_add_distrib,Finset.sum_mul,map_sum,map_mul,
        Finset.mul_sum,mul_assoc]
      rw [add_comm]
      congr 1
      rw [Finset.sum_comm]
    rintro (i|j) hi z hz
    · change t*z + κ * log (v.abv (a i)) ≤ g i z * z
      have hz' := (D.scale κ hk).pos.trans_le hz.1
      rw [show g i z = _ from Band.lid_of_mem _ _ _ _ hz]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hz'.le)
      rw [add_mul,div_mul_cancel₀ _ hz'.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bounds i hi) hk.le)
    simp only [Sum.elim_inr,Band.up_of_mem _ _ _ hz]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
      (log_nonpos (v.abv.nonneg _) (small j)))).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) ((D.scale κ hk).pos.le.trans hz.1))

#print axioms Expansion.read
end ErdosWoods.Comparison.Orders.Discount
