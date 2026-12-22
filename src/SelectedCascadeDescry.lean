import SelectedCascadeRung
/-! The first valuation is exactly a cumulative sum of the shifted edge weights. -/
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

variable {P e} {v : FinPlace K} {n : ℕ} {B : P.Schedule v 0}
  {T c : ℝ} [Fintype D]
open Beam.Links

variable {S : Gauss.System e} (Z : Zoom S)
  (H : Door B Δ T c)
namespace Door


def chart : Chart Z B T where
  ok := H.ok
  z l := forward (armed Δ) (S.arena.x (first B Δ T c (Z.b l)) ∘ some)
  av l d t := by
    let w := first B Δ T c (Z.b l)
    let z := S.arena.x w ∘ some
    have hz (s) : (S.lab (Z.cold v l)).av (sig z d s) =
        exp (-(rank B Δ T d s / (Z.b l:ℝ))) :=
      (S.generic_lab _).av_x w _
    unfold forward
    split
    next hd =>
      exact Beam.Links.chain_value (S.lab (Z.cold v l)) (b:=(Z.b l:ℝ))
        (fun j => P.score B.h T B.δ B.β d (j,t.2))
        (fun j => sig z d (j,t.2)) (fun j => by
          simpa [rank,Beam.Links.score,hd] using hz (j,t.2)) t.1
    next hd =>
      simpa [rank,Beam.Links.score,hd,z,w] using hz t

def W (B : P.Schedule v 0) (Δ : Finset D) (T c : ℝ) (i : Point Δ N) : Scalars (Z.coldLab v) :=
  fun l => S.arena.x (first B Δ T c (Z.b l)) (Bank.edgeVar P (Z.b l) i)

def turn (B : P.Schedule v 0) (Δ : Finset D) (T c : ℝ) : Scalars (Z.coldLab v) :=
  fun l => (1:S.B)-S.arena.x (first B Δ T c (Z.b l)) none

theorem tiny (i : Point Δ N) : Tiny (Z.coldLab v) (W Z B Δ T c i)
    (rank B Δ T i.1 (i.2,none)) :=
  fun l => ((S.generic_lab (Z.cold v l)).av_x (first B Δ T c (Z.b l))
    (Bank.edgeVar P _ i)).le

include H

theorem integral (i : Point Δ N) : Tiny (Z.coldLab v) (W Z B Δ T c i) 0 :=
  (tiny Z i).mono ((mul_nonneg (by norm_num) H.pos).trans (H.bound ..))

theorem coverRoot (i : Δ) :
    Tiny (Z.coldLab v) (W Z B Δ T c (root i) / (chart Z H).run.gauge i)
      ((H.C.lead i).f.edge 0) := by
  intro l
  have h := tiny (Δ:=Δ) (T:=T) (c:=c) (B:=B) Z (root i) l
  simp only [root,H.head] at h
  rw [Pi.div_apply,map_div₀,(chart Z H).run.av_gauge]
  refine (div_le_div_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [←exp_sub]; congr 1;ring

theorem bill (i : Hop Δ N) :
    Tiny (Z.coldLab v) (W Z B Δ T c (dst i)) (H.C.amount (dst i)) := by
  rw [Plot.amount_dst,←H.next i.1 i.2 none]
  exact tiny Z (dst i)

theorem charged : Tiny (Z.coldLab v) (turn Z B Δ T c) (1-H.C.W) := by
  intro l
  have h : (1-H.C.W) = -c := by rw [H.eq]; ring
  rw [h,turn,sub_eq_add_neg]
  apply ((S.lab (Z.cold v l)).ultra ..).trans
  apply max_le
  · rw [map_one,one_le_exp_iff,neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.pos) ((Z.coldLab v).b_pos l).le
  · rw [AbsoluteValue.map_neg]
    exact ((S.generic_lab _).av_x _ _).le

#print axioms coverRoot
end Door
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
