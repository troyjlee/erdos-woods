import SelectedCascadeClearance
/-! One simultaneous bank certified at every sufficiently large power grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (τ : F →+* ℂ) (w : Port P n → ℂ) {α : ℝ}
open Hermite

variable {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)

variable {r ε M : ℝ} {H h : ℕ} {g : Sheet (board P Δ) N}
  {σ : K →+* ℂ}

variable {S : InfinitePlace K → Sheet (board P Δ) N}


variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ F] {κ : ℝ}

include hz hq in
theorem stocked (a : ∀ z, data (S z) v α r ε M H q)
    (hd : Dedicated P Δ) (hk : 0 < κ)
    (hf : FitsInput P Δ M) (hr : 0 < r) (hr' : r < 1) (he : 0 < ε) :
    Furnished e hd hk (gauges S α r) (install a) α H (cost S + 3*ε) := by
  intro T
  filter_upwards [clearance S he] with n hu
  intro hn
  obtain ⟨h,hc,hh⟩ := ((eventually_all.mpr fun σ : K →+* ℂ =>
    (install a (InfinitePlace.mk σ)).enclosed e (mirror (InfinitePlace.mk σ))
      (surface (S (InfinitePlace.mk σ)) α r H n σ) (charge P Δ α)).and
        (eventually_ge_atTop (Nat.card (P.Assign n)))).exists
  obtain ⟨y,hy,hy'⟩ := P.rms_rig (b:=(n:ℝ)) e 1 T
  let _ : NeZero q := ⟨hq.ne'⟩
  exact ⟨h,hh,ceiling S n ε y,Turn P q,inferInstance,inferInstance,spin P hz hq Δ n,
    hu y hy',funded e hz hq a hd hk hf hr hr' he hn hy hc hh⟩


variable [Bose] {e} {S₀ : Gauss.System e}

theorem issue (Z : Zoom S₀) (S : InfinitePlace K → Sheet (board P Δ) N)
    (v : FinPlace K) (hd : Dedicated P Δ) (hk : 0 < κ)
    (hr : 0 < r) (hr' : r < 1) (he : 0 < ε) (α : ℝ) :
    ∀ᶠ T in atTop, Certified Z P (armed Δ) v hk
      (fun σ => pathCost P κ α σ (gauges S α r σ)) α (cost S + 3*ε) T := by
  obtain ⟨M,hM⟩ := uniform P Δ
  obtain ⟨H,hH⟩ := (eventually_all.mpr fun w =>
    (S w).program (local_dense v) hr hr' (charge_pos P Δ α) he M).exists
  obtain ⟨q,hq,hq'⟩ := ((eventually_all.mpr hH).and (eventually_gt_atTop 0)).exists
  let a (w : InfinitePlace K) := (hq w).some
  let _ : NeZero q := ⟨hq'.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F q
  exact furnish Z hd hk _ _ (Nat.cast_nonneg H)
    (stocked e hζ hq' a hd hk hM hr hr' he)

#print axioms issue
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
