import OrdersAllowance
import OrdersCooling
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance

/-!
# Neutral substitution with independent orders and flags

The short rows are passed in via a finite selection at each precision.
The proof uses one product formula on the entire auxiliary test. There is
no separate exceptional-set charge for choosing different bases at
different places, nor for using different bands on each block.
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
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
namespace Family
variable (Y : Family K A I) (R : AuxRows K I p) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
variable (hk : 0 < κ)
variable (P : System K) (T : Test K A)
variable (S : Finset (FinPlace K)) (F : FinPlace K → ∀ j, Flag K (I j))
variable (P₀ : ∀ j, Set (Pole K (I j))) (δ : ℝ)

def Selected (hd : ∀ j, 0 ≤ d j) (hk : 0 < κ) : Prop :=
  ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ B : ℝ,
    ∃ w : FinPlace K, w.abv (discr K) = 1 ∧ B ≤ log w.resPrime.val ∧
      ∃ R : AuxRows K I w.resPrime, κ * (Y.star R hd hk).fee ≤ ε ∧
        (∀ v ∈ S, ∀ j σ i k,
          Admissible v σ (F v j) (R.part j σ i) (R.row j σ i k)) ∧
        ∃ r : FinPlace K → ℝ, (∀ v, r v ∈ Set.Icc (0:ℝ) 1) ∧
          (∀ V : Finset (FinPlace K),
            ∑ v ∈ V, v.place.weight * r v ≤ C * log w.resPrime.val) ∧
          ∀ v ∉ S, (0 < r v → v.abv (discr K) = 1 ∧ Y.Supply T hk P₀ δ v)
            ∧ Afford R P₀ v δ (r v)

omit [Finite X] [Nonempty X] [Fintype J] [∀ j, Fintype (I j)] in
theorem finite_cover : ∀ᶠ V : Finset (FinPlace K) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have good : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    have bad := eventually_cofinite.mp good
    filter_upwards [eventually_ge_atTop bad.toFinset] with V hV
    simp only [Test.Covered,Test.all_win]
    exact fun v hv => by_contra fun h => hv (hV (bad.mem_toFinset.mpr h))
  | add x y hx hy =>
    filter_upwards [hx,hy] with V h k
    exact (Test.all_add ..).mpr ⟨h,k⟩

def thermal : ℝ :=
  ∑ v ∈ S, v.place.weight *
    (P.C.cost (T + Y.direct 0) - (P.W v κ).cost (T + Y.localTest (F v)))

variable [IsGalois ℚ K] [Profiles]

theorem substitute_allowance {cT : ℝ} (ht : T.Pure)
    (ha₀ : Allowance P κ T cT) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hδ : 0 ≤ δ) (hs : Y.Selected T S F P₀ δ hd hk) :
    Y.thermal (κ:=κ) P T S F ≤ P.C.cost (T + Y.direct d) - P.C.cost (T + Y.direct 0) + cT := by
  obtain ⟨C,hC,choose⟩ := hs
  let n (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  have hc := charge_pos n hn S ∅ hC.le
  refine le_of_forall_pos_le_add fun a ha => ?_
  let ε := a / charge n S ∅ C
  have hε : 0 < ε := div_pos ha hc
  rw [←div_mul_cancel₀ a hc.ne']
  obtain ⟨B,hB⟩ := Y.cold_gap hd hk P ht' T hε
  obtain ⟨w,hu,hb,R,fee,ok,r,range,cost,out⟩ := choose ε hε (max B 1)
  obtain ⟨V,all,subset⟩ := ((finite_cover (T + Y.star R hd hk)).and
    (eventually_ge_atTop S)).exists
  have hL := (max_le_iff.mp hb).2
  have gap := hB hu (max_le_iff.mp hb).1 R
  have pf := ha₀ _ all
  have result := balance n hn (show Disjoint S ∅ by simp) subset (Finset.empty_subset V)
    (wf:=fun v => (P.W v κ).cost (T + Y.localTest (F v))) (w0:=fun _ => 0)
    hε hL gap
    (pf.trans (add_le_add (add_le_add (sub_le_sub (Y.cold R hd hk P T ht) le_rfl) le_rfl) fee))
    (fun v hv => Y.shifted R hd hk P T (F v) (ok v hv))
    (by simp) (fun v => (range v).1) cost
    (fun v hv _ => Y.outside R hd hk P T ht ht' hδ (range v) (out v hv).1 (out v hv).2)
  rw [Finset.sum_empty,add_zero] at result
  exact result

open scoped Topology

theorem limit_allowance {cT : ℝ} (ht : T.Pure)
    (ha₀ : Allowance P κ T cT) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hδ : 0 ≤ δ) (Δ : J → ℝ)
    (hs : ∀ᶠ a in 𝓝[<] (1:ℝ), ∃ hd : ∀ j, 0 ≤ a * Δ j, Y.Selected T S F P₀ δ hd hk) :
    Y.thermal (κ:=κ) P T S F ≤ P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + cT := by
  have hc : Continuous fun a : ℝ => P.C.cost (T + Y.direct (fun j => a * Δ j)) :=
    P.C_transfer.continuous_cost fun x y t _ =>
      (Test.Mix.refl T t).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        .run (le_of_eq (by ring)))
  have h := hc.continuousWithinAt (x:=1) (s:=Set.Iio (1:ℝ))
  have H := ((h.tendsto.sub_const (P.C.cost (T + Y.direct 0))).add_const (cT))
  simp only [one_mul] at H
  refine ge_of_tendsto H ?_
  filter_upwards [hs] with a ha
  obtain ⟨hd,hsel⟩ := ha
  exact Y.substitute_allowance hd hk P T S F P₀ δ ht ha₀ ht' hδ hsel

theorem substitute (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hδ : 0 ≤ δ) (hs : Y.Selected T S F P₀ δ hd hk) :
    Y.thermal (κ:=κ) P T S F ≤ P.C.cost (T + Y.direct d) - P.C.cost (T + Y.direct 0) + κ*T.fee  :=
  Y.substitute_allowance hd hk P T S F P₀ δ ht (.separate _ hk T) ht' hδ hs

theorem limit (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hδ : 0 ≤ δ) (Δ : J → ℝ)
    (hs : ∀ᶠ a in 𝓝[<] (1:ℝ), ∃ hd : ∀ j, 0 ≤ a * Δ j, Y.Selected T S F P₀ δ hd hk) :
    Y.thermal (κ:=κ) P T S F ≤ P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + κ*T.fee  :=
  Y.limit_allowance hk P T S F P₀ δ ht (.separate _ hk T) ht' hδ Δ hs

end Family
#print axioms Family.limit
end ErdosWoods.Comparison.Orders.Discount
