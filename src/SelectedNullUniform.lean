import SelectedNullPairing

/-!
# Uniformity in the coefficient and the test profile

The packet theorem allows a different bounded test at every truncation.
Choosing one counterexample when available upgrades the limit to an
estimate simultaneously for all tests. The coefficient estimate then
depends only on the fixed finite alphabet.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

variable {k : Mode} {f : ℕ → ℝ} {T : ℕ}

theorem Cancels.uniform (h : Cancels k f T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ g : ℕ → ℝ, g 0 = 0 → g (T*i) = 0 →
      (∀ n, |g n| ≤ 1) → |cross k (T*i) f g| ≤ ε := by
  let good (i : ℕ) (g : ℕ → ℝ) := g 0 = 0 ∧ g (T*i) = 0 ∧ ∀ n, |g n| ≤ 1
  let bad (i : ℕ) (g : ℕ → ℝ) := good i g ∧ ε < |cross k (T*i) f g|
  have hw (i : ℕ) : ∃ g, good i g ∧ ((∃ u, bad i u) → bad i g) := by
    by_cases e : ∃ u, bad i u
    · obtain ⟨u,hu⟩ := e
      exact ⟨u,hu.1,fun _ => hu⟩
    exact ⟨0,by simp [good],fun hh => (e hh).elim⟩
  choose g hg hs using hw
  have hz := h.vanish g (fun i => (hg i).1) (fun i => (hg i).2.1)
    1 (fun i => (hg i).2.2)
  filter_upwards [hz.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))]
    with i hi u h₀ h₁ h₂
  exact le_of_not_gt fun h₃ => hi.not_ge (hs i ⟨u,⟨h₀,h₁,h₂⟩,h₃⟩).2.le

theorem Cancels.homogeneous (h : Cancels k f T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ g : ℕ → ℝ, g 0 = 0 → g (T*i) = 0 →
      ∀ C : ℝ, (∀ n, |g n| ≤ C) → |cross k (T*i) f g| ≤ C*ε := by
  filter_upwards [h.uniform he] with i hi g h0 hN C hc
  have hn := hc 0
  rw [h0,abs_zero] at hn
  rcases hn.eq_or_lt with hh|hp
  · subst C
    have hzero : g = 0 := funext fun n => abs_nonpos_iff.mp (hc n)
    rw [hzero,cross_symm]
    simpa only [zero_smul,zero_mul,abs_zero] using (le_of_eq
      (congrArg abs (cross_smul k (T*i) (0:ℕ→ℝ) f (0:ℝ))))
  let g' := C⁻¹ • g
  have hg' := hi g' (by simp [g',h0]) (by simp [g',hN]) fun n => by
    rw [show g' n = C⁻¹*g n by rfl,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hc n
  have e : g = C • g' := (smul_inv_smul₀ hp.ne' g).symm
  rw [e,cross_symm,cross_smul,cross_symm k _ g',abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hg' hp.le

theorem cross_sum {α : Type} (k : Mode) (N : ℕ) (L : Finset α)
    (a : α → ℕ → ℝ) (g : ℕ → ℝ) :
    cross k N (∑ l ∈ L, a l) g = ∑ l ∈ L, cross k N (a l) g := by
  induction L using Finset.induction_on with
  | empty =>
    simpa using cross_smul k N (0:ℕ→ℝ) g (0:ℝ)
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,cross_add,ih]

#print axioms Cancels.homogeneous
end ErdosWoods.Comparison.Orders.Null
