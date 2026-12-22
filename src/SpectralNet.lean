import SpectralRemaining

/-!
# Limit of the local arithmetic price on the chosen profiles

All terms are evaluated on a single sequence of mesh sizes.
After taking the limit no choice of arithmetic prism, rational
sample, history, or test frame occurs in the numerical value.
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

def traceLimit (H N : ℕ) :=
  Fintype.card Gal(E/ℚ) *
    (Descent.different v.resPrime E / 2 * Trace.squares H N +
      Trace.localContact H N A.last v.resPrime.val) + r.detTotal v A t +
  Fintype.card Gal(E/ℚ) * (flagRate (Row.ratio y j) v.resPrime.val / 2) * Trace.length H N

def primaryLimit (s : Size) :=
  r.lifts.degree * (r.volumeLog s (Local.reading j (Row.ratio y j)) v -
    r.finitePart v s - log v.resPrime.val * Prices.fee s v.resPrime.val) +
    r.lifts.degree * (Descent.different v.resPrime E / 4 * squareMass s)

def limitAt (H N : ℕ) :=
  J n * r.primaryLimit v s +
    Symmetric.rank n * (n:ℝ)^2 * r.traceLimit v A t H N

theorem trace_limit (h : A.Carries t H N) :
    Tendsto (fun m => (A.refineAt (Row.ratio y j) v m).estimate (r.traceValue v A D t))
      atTop (𝓝 (r.traceLimit v A t H N)) := by
  let q := Row.ratio y j
  have he (m : ℕ) :
      (A.refineAt q v m).estimate (r.traceValue v A D t) =
        Fintype.card Gal(E/ℚ) *
          (Descent.different v.resPrime E / 2 * Trace.squares H N +
            Trace.localContact H N A.last v.resPrime.val) + r.detTotal v A t +
        (A.refineAt q v m).estimate (displacement v A t q) := by
    let W := A.refineAt q v m
    unfold traceValue
    rw [Haar.Division.estimate_add,Haar.Division.estimate_add,
      trace_estimate v A t W D.Q D.hom h (A.refine_subset q v m),
      r.determinant_estimate v A D t W (A.refine_subset q v m)]
    rfl
  exact ((displacement_limit v A t q h).const_add _).congr (fun m => (he m).symm)

theorem primary_limit :
    Tendsto (fun m => (A.refineAt (Row.ratio y j) v m).estimate
      (fun u => r.basic v D (s:=s) u + r.residue v D (s:=s) u))
      atTop (𝓝 (r.primaryLimit v s)) := by
  simp_rw [Haar.Division.estimate_add]
  refine ((r.packetNet_limit v D s (A.panelCuts v.resPrime)).add_const _).congr ?_
  intro m
  exact congrArg ((A.refineAt (Row.ratio y j) v m).estimate (r.basic v D (s:=s)) + ·)
    (r.residue_estimate v D (s:=s)
      (extra:=Haar.sampleCuts v.resPrime (A.panelCuts v.resPrime)
        (Haar.step (Row.ratio y j) v (Haar.tol m))) (A.refineAt (Row.ratio y j) v m)).symm

def sampledAt (m : ℕ) :=
  (A.refineAt (Row.ratio y j) v m).estimate (r.panelValue v A D t n)

theorem sampled_limit (h : A.Carries t H N) :
    Tendsto (r.sampledAt v A D t n) atTop (𝓝 (r.limitAt v A t n H N)) := by
  refine (((r.primary_limit v A D).const_mul (J n)).add
    ((r.trace_limit v A D t h).const_mul (Symmetric.rank n * (n:ℝ)^2))).congr ?_
  intro m
  unfold sampledAt panelValue
  simp only [Haar.Division.estimate_add,Haar.Division.estimate_scale]

#print axioms sampled_limit
end ErdosWoods.Comparison.Orders.Radicals
