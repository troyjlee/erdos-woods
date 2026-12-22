import OrdersSyndetic

/-!
# Independent neutral substitution from the row lemma

This is the D3 reduction for a finite family of arbitrary ranks.
Headroom is needed only at cofinitely many places. It is not
multiplied by the number of poles, and it may be arbitrarily small.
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
variable [IsGalois ℚ K]

omit [IsGalois ℚ K] in
theorem select (hpnt : PrimeEstimate.Result)
    (hb : ∀ j, (P₀ j).Finite) (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v)
    (hr : Syndetic S F P₀ d) :
    Y.Selected T S F P₀ δ hd hk := by
  obtain ⟨c,hc,B,hB⟩ := budget hpnt (bounded_of_finite hb) hδ (discr_unit.and hs)
  obtain ⟨C,hC,z,choose⟩ := choose_rows S F P₀ d hpnt hr
  refine ⟨c*C,mul_pos hc hC,fun ε hε R => ?_⟩
  obtain ⟨w,hw,hL,m,hm,hU⟩ := choose R
  obtain ⟨B',fee⟩ := Y.small_fee hd hk z hε m
  obtain ⟨U,rfl,large,ratio,short,flag,out⟩ := hU (max B B')
  obtain ⟨a,range,cost,hit⟩ := hB U (fun j σ i => (le_max_left ..).trans (large j σ i))
  refine ⟨w,hw,hL,U,fee U rfl (fun j σ i => (le_max_right ..).trans (large j σ i)) ratio short,
    flag,a,range,fun V => ?_,fun v hv => ⟨(hit v).1,(hit v).2 (out v hv)⟩⟩
  rw [mul_assoc]
  exact (cost V).trans (mul_le_mul_of_nonneg_left hm hc.le)

open scoped Topology

theorem neutral [Profiles] (hpnt : PrimeEstimate.Result)
    (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j) (Δ : J → ℝ) (hdΔ : ∀ j, 0 ≤ Δ j)
    (hb : ∀ j, (P₀ j).Finite) (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v)
    (hr : ∀ᶠ a in 𝓝[<] (1:ℝ), Syndetic S F P₀ (fun j => a * Δ j)) :
    (∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.direct 0) - (P.W v κ).cost (T + Y.localTest (F v)))) ≤
      P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + κ*T.fee := by
  refine Y.limit hk P T S F P₀ δ ht ht' hδ.le Δ ?_
  filter_upwards [hr,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with a row pos
  have hd : ∀ j, 0 ≤ a * Δ j := fun j => mul_nonneg (show 0 < a from pos).le (hdΔ j)
  exact ⟨hd,Y.select hd hk T S F P₀ δ hpnt hb hδ hs row⟩

end Family
#print axioms Family.neutral
end ErdosWoods.Comparison.Orders.Discount
