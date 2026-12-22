import SelectedNullCharge
import SpectralSimultaneous

/-!
# Measured prices for a translated common trace

The contact and displacement terms use the enlarged trace, while
the primary term and the tolerance estimates are unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map J interaction)
open Selected Relative Descent Discount Filter
open scoped Classical Topology
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {L H N : ℕ} {f : ℕ → ℝ}


theorem grid_trace_estimate (P : Prism v.resPrime E) (hh : Homogeneous P)
    (h : A.Follows t L H N f) (sub : A.panelCuts v.resPrime ⊆ C) :
    Y.estimate (fun u => interaction P (traces v A t u)) =
      Fintype.card Gal(E/ℚ) *
        (Descent.different v.resPrime E / 2 * Null.squares L H N f +
          Null.localContact L H N A.last v.resPrime.val f) := by
  have he := Y.estimate_congr _ _ (fun u hu =>
    trace_interaction v A t P hh (u:=u) hu.1)
  rw [he,Haar.Division.estimate_scale,Haar.Division.estimate_add,
    Haar.Division.estimate_scale,h.correlation_estimate _ _ _ sub,pow_zero,
    Haar.Division.estimate_scale,Haar.Division.estimate_sum]
  unfold Null.localContact Null.squares
  simp only [fun e => h.correlation_estimate v.resPrime e Y sub]

def gridTraceLimit (L H N : ℕ) (f : ℕ → ℝ) :=
  Fintype.card Gal(E/ℚ) *
    (Descent.different v.resPrime E / 2 * Null.squares L H N f +
      Null.localContact L H N A.last v.resPrime.val f) + r.detTotal v A t +
  Fintype.card Gal(E/ℚ) * (flagRate (Row.ratio y j) v.resPrime.val / 2) *
    Null.length (L*H*N) f

def gridLimitAt (L H N : ℕ) (f : ℕ → ℝ) :=
  J n * r.primaryLimit v s +
    Symmetric.rank n * (n:ℝ)^2 * r.gridTraceLimit v A t L H N f

theorem grid_displacement_limit (q : Ratio) (h : A.Follows t L H N f) :
    Tendsto (fun m => (A.refineAt q v m).estimate (displacement v A t q)) atTop
      (𝓝 (Fintype.card Gal(E/ℚ) * (flagRate q v.resPrime.val / 2) * Null.length (L*H*N) f)) := by
  simp_rw [displacement_estimate,← h.logarithmic_eq]
  exact (A.ordinary_limit q v _).const_mul _

theorem grid_trace_limit (h : A.Follows t L H N f) :
    Tendsto (fun m => (A.refineAt (Row.ratio y j) v m).estimate (r.traceValue v A D t))
      atTop (𝓝 (r.gridTraceLimit v A t L H N f)) := by
  let q := Row.ratio y j
  have he (m : ℕ) :
      (A.refineAt q v m).estimate (r.traceValue v A D t) =
        Fintype.card Gal(E/ℚ) *
          (Descent.different v.resPrime E / 2 * Null.squares L H N f +
            Null.localContact L H N A.last v.resPrime.val f) + r.detTotal v A t +
        (A.refineAt q v m).estimate (displacement v A t q) := by
    let W := A.refineAt q v m
    unfold traceValue
    rw [Haar.Division.estimate_add,Haar.Division.estimate_add,
      grid_trace_estimate v A t W D.Q D.hom h (A.refine_subset q v m),
      r.determinant_estimate v A D t W (A.refine_subset q v m)]
    rfl
  exact ((grid_displacement_limit v A t q h).const_add _).congr (fun m => (he m).symm)

theorem grid_sampled_limit (h : A.Follows t L H N f) :
    Tendsto (r.sampledAt v A D t n) atTop (𝓝 (r.gridLimitAt v A t n L H N f)) := by
  refine (((r.primary_limit v A D).const_mul (J n)).add
    ((r.grid_trace_limit v A D t h).const_mul (Symmetric.rank n * (n:ℝ)^2))).congr ?_
  intro m
  unfold sampledAt panelValue
  simp only [Haar.Division.estimate_add,Haar.Division.estimate_scale]

variable (B : Finset ℕ)

def gridExactSum (L H N : ℕ) (f : ℕ → ℝ) :=
  ∑ v ∈ points E B, v.place.weight * r.gridLimitAt v A t n L H N f

theorem grid_sum_limit (h : A.Follows t L H N f) :
    Tendsto (r.sampledSum A t n B) atTop (𝓝 (r.gridExactSum A t n B L H N f)) := by
  exact tendsto_finsetSum _ (fun v _ =>
    (r.grid_sampled_limit v A (r.paired v) t n h).const_mul _)

theorem grid_simultaneous (hy : Row.Ready y s.cut) (h : A.Follows t L H N f) (ht : A.Enough t)
    (hn : Even n) (sub : relevant s y ⊆ B) (pr : ∀ p ∈ B, Nat.Prime p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, Haar.tol m < ε ∧
      r.gridExactSum A t n B L H N f - ε < r.sampledSum A t n B m ∧
      (r.sheet A t n (zero_le_one.trans (tol_scale m))).Useful (points E B) ∧
      ∀ v : FinPlace E, Nonempty (LowTest r v A (r.paired v) t n
        (A.refineAt (Row.ratio y j) v m) (1 + Haar.tol m)) := by
  filter_upwards [Haar.tol_limit.eventually (gt_mem_nhds hε),
    (r.grid_sum_limit A t n B h).eventually (lt_mem_nhds (sub_lt_self _ hε))] with m hm hs
  refine ⟨hm,hs,r.row_sheet A t n _ hy (tol_scale m) sub pr,fun v => ?_⟩
  exact r.low_exists v A (r.paired v) t n _ hy ht hn (zero_le_one.trans (tol_scale m))
    fun _ hI => A.refine_ratio _ v m hI

#print axioms grid_simultaneous
end ErdosWoods.Comparison.Orders.Radicals
