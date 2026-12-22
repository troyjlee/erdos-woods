import SpectralNet
import SpectralStable
import SpectralPreparation

/-!
# One refinement for every finite place

We choose a compatible pair of arithmetic prisms once at each place.
A single mesh index then gives all the local lower tests and a useful
sheet. The prices converge in the weighted sum for any fixed enlarged
set of primes.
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
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i k : ℕ} (g : Gal(E/ℚ))
open ErdosWoods.Comparison.Orders.Symmetric (contact contact_comm interaction cross prior)


open ErdosWoods.Comparison.Orders.Symmetric (J)
open Filter
open scoped Topology
variable {H N : ℕ}

def paired : DualPair v.resPrime r.coeff.val.toRingHom :=
  letI := r.coeff_galois
  Classical.choice (dualPair_exists _ _)

variable (B : Finset ℕ)

def sampledSum (m : ℕ) :=
  ∑ v ∈ points E B, v.place.weight * r.sampledAt v A (r.paired v) t n m

def exactSum (H N : ℕ) :=
  ∑ v ∈ points E B, v.place.weight * r.limitAt v A t n H N

theorem sum_limit (h : A.Carries t H N) :
    Tendsto (r.sampledSum A t n B) atTop (𝓝 (r.exactSum A t n B H N)) := by
  exact tendsto_finsetSum _ (fun v _ =>
    (r.sampled_limit v A (r.paired v) t n h).const_mul _)

theorem tol_scale (m : ℕ) : 1 ≤ 1 + Haar.tol m := le_add_of_nonneg_right (Haar.tol_pos m).le

theorem simultaneous (hy : Row.Ready y s.cut) (h : A.Carries t H N) (ht : A.Enough t)
    (hn : Even n) (sub : relevant s y ⊆ B) (pr : ∀ p ∈ B, Nat.Prime p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, Haar.tol m < ε ∧
      r.exactSum A t n B H N - ε < r.sampledSum A t n B m ∧
      (r.sheet A t n (zero_le_one.trans (tol_scale m))).Useful (points E B) ∧
      ∀ v : FinPlace E, Nonempty (LowTest r v A (r.paired v) t n
        (A.refineAt (Row.ratio y j) v m) (1 + Haar.tol m)) := by
  filter_upwards [Haar.tol_limit.eventually (gt_mem_nhds hε),
    (r.sum_limit A t n B h).eventually (lt_mem_nhds (sub_lt_self _ hε))] with m hm hs
  refine ⟨hm, hs, r.row_sheet A t n _ hy (tol_scale m) sub pr, fun v => ?_⟩
  exact r.low_exists v A (r.paired v) t n _ hy ht hn (zero_le_one.trans (tol_scale m))
    fun _ hI => A.refine_ratio _ v m hI

#print axioms simultaneous
end ErdosWoods.Comparison.Orders.Radicals
