import SpectralAvailable
import OrdersB4

/-!
# Uniform budget conditions for the actual channels

Every active local depth is bounded by the total joint precision.
A single upper height absorbs the multiplier at every active position,
and the frame can be chosen after all the height requirements.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice Filter Finset
open ErdosWoods.Comparison.Orders.Symmetric (Rows)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {α γ J : Type} {R : Panels (v := v) P α} {n : ℕ}

structure Panels.Room (R : Panels (v := v) P α) (n : ℕ) (b : Budget v.resPrime) : Prop where
  shifts : ∀ a ∈ R.parts, ∀ s ∈ R.main a ++ R.offset a, s.1 ≤ b.shifts
  precision : ∀ a ∈ R.parts, R.precisionNeeded n a ≤ b.n

theorem Channels.Assigned.covers {U : Channels R γ J} {E : γ → Rows n → 𝓞 K}
    (h : U.Assigned E) (hb : R.Room n b) : U.Covers b := by
  intro a ha i j hj
  obtain ⟨k,hs,hd,_⟩ := h a ha i j hj
  refine ⟨hb.shifts a ha _ hs,le_trans (Nat.mul_le_mul_left 2 hd) ?_⟩
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (hb.precision a ha)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_lt_succ k.isLt) List.count_le_length)
    List.count_le_length

theorem Channels.fits_large [Fintype γ] (U : Channels R γ J) {q : 𝓞 K} (hq : q ≠ 0)
    (t : α → ℝ) : ∀ᶠ H : ℝ in atTop, U.Fits q t (fun _ => H) := by
  unfold Fits
  refine (R.parts.eventually_all).mpr fun a _ => eventually_all.mpr fun i =>
    ((U.index a i).eventually_all).mpr fun j _ => ?_
  let z := U.depth a i j * P.w (U.slot j) (P.of q)
  filter_upwards [eventually_ge_atTop (z/(R.band a).lo+t a)] with H hH
  exact ⟨nonzero P hq _,(div_le_iff₀' (R.band a).pos).mp (le_sub_iff_add_le.mpr hH)⟩

theorem Panels.frame_room (R : Panels (v := v) P α) (n : ℕ)
    (hav : Available v P) (Z : ScaledModel v κ) (hk : 0 < κ) (d : ℝ) (ℓ : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame Z.series P b), Ready T ∧ R.Room n b ∧ ℓ ≤ b.n ∧
      ∀ a ∈ R.parts, ∀ u : ℝ, 0 ≤ u → u ≤ d →
        (Strip.rect b (R.band a) u).Flat (R.band a) u := by
  obtain ⟨b,T,hr,he,hs,hb⟩ := available hav Z hk (R.energyNeeded (fun _ => max d 0))
    (R.parts.sup R.shiftsNeeded) (max ℓ (R.parts.sup (R.precisionNeeded n)))
  refine ⟨b,T,hr,⟨?_,?_⟩,(le_max_left ..).trans hb,?_⟩
  · intro a ha s hx
    exact le_trans (Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr hx))
      ((Finset.le_sup (f := R.shiftsNeeded) ha).trans hs)
  · intro a ha
    exact le_trans (Finset.le_sup (f := R.precisionNeeded n) ha) ((le_max_right ..).trans hb)
  · intro a ha u hu hd
    have pos (i : α) := ((R.band i).pos.trans (R.band i).lt).le
    apply Strip.rect_flat hu
    refine (mul_le_mul_of_nonneg_left (hd.trans (le_max_left _ 0)) (pos a)).trans ?_
    exact le_trans (Finset.single_le_sum (f := fun i => (R.band i).hi * max d 0)
      (fun i _ => mul_nonneg (pos i) (le_max_right ..)) ha) he

#print axioms Panels.frame_room
#print axioms Channels.fits_large
end ErdosWoods.Comparison.Orders.Jet
