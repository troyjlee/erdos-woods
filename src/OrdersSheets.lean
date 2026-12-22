import OrdersPeriod
import OAI.NumberTheory.Beal.SectorTap.Tile
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

/-!
# Extracting a residue digit with different bands on each conjugate

Only the period selected below all input bands is shared. All input
bands do their own periodic covering, with a stride fixing Frobenius.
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
variable {ι : Type} [Fintype ι] {I : Sector}
variable {D : Gal(K/ℚ) → ι → Band} {e : ℕ}
open NeutralSubstitution
variable [Profiles]

theorem digit {x : W.Val (fun _ => 𝓞 K)}
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (he : 0 < e) (hf : frob v ^ e = 1)
    (cover : ∀ σ, Cycle v.resPrime e (D σ)) (ht : 0 ≤ t)
    (low : ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ i, L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have : Nonempty ι := (cover 1 1 one_pos).nonempty
  obtain ⟨⟨σ,i⟩,_,min⟩ := Finset.univ.exists_min_image
    (fun j : Gal(K/ℚ) × ι => (D j.1 j.2).lo) Finset.univ_nonempty
  let R := Strip.period v.resPrime _
    (div_pos (D σ i).pos (one_pos.trans (Jets.prime_gt v.resPrime)))
  have hi : R.hi = (D σ i).lo :=
    mul_div_cancel₀ _ (one_pos.trans (Jets.prime_gt v.resPrime)).ne'
  have src : Jets.Lower K := fun w => Jet.arithmetic_prism w
  refine period_at src hk hu (D:=R) (I:=I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D σ i).lt.le ht).trans (low σ i)
  intro τ
  refine cover_one src hk hu he hf (cover τ) ht (low τ) (hx τ) fun k => ?_
  rw [hi]
  exact min (τ,k) (Finset.mem_univ _)

abbrev play {m : ℕ} (x : ModO K m) := ModO.rep (RingOfIntegers.basis K) x

def sheet (I : Sector) (t : ℝ) (D : Gal(K/ℚ) → ι → Band) (m : ℕ) :
    Test K (Env.atom I (ModO K m)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D σ i) t

omit [Profiles] [IsGalois ℚ K] in
theorem sheet_view {m : ℕ} [NeZero m] {x : W.Val (fun _ => ModO K m)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K m)) x) :
    W.Sees ((sheet I t D m).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [sheet,Test.read_sum,World.sees_finset_sup,ha,true_and,Finset.mem_univ,
    forall_true_left,Test.read_win,Win.sees_read,Win.slope_one (w:=Win.marker _ _ _) rfl,
    Band.lid_zero]
  rfl

theorem sheet_cost (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (he : 0 < e) (hf : frob v ^ e = 1)
    (cover : ∀ σ, Cycle v.resPrime e (D σ)) [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (sheet I t D v.resPrime.val) := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i : Gal(K/ℚ) × ι =>
    t * (D i.1 i.2).hi / log v.resPrime.val)).bddAbove
  let k := max 1 B
  have hk : 0 < k := lt_max_of_lt_left zero_lt_one
  have low (σ : Gal(K/ℚ)) (i : ι) : t * (D σ i).hi ≤ k * log v.resPrime.val :=
    (div_le_iff₀ (prime_log_pos _)).mp ((hB (Set.mem_range_self (σ,i))).trans (le_max_right ..))
  apply le_trans _ (P.dom v hk (by simp [sheet,Test.Pure,Win.marker]))
  transfer_price P.W_transfer v hk
  intro Z
  have cost : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card,Nat.cast_pow,log_pow]
    ring
  rw [← Asymptotic.const_le (u:=Z.U),cost,Z.const_testPrice,←Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have got := digit hk hu he hf cover ht low ((sheet_view hx.assigns).mp hx)
  simpa [play] using got

#print axioms sheet_cost
end ErdosWoods.Comparison.Orders.Discount
