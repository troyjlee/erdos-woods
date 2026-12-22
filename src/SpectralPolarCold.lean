import SpectralWarmPrice

/-!
# Transfer the entire candidate sum to zero scale
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Discount WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] {Y : J → Type} [∀ c, Fintype (Y c)] [∀ c, Nonempty (Y c)]
  {B : ∀ c, Env (Y c)} {U : Test K A} {S : ∀ c, Test K (B c)}
  {F W : ∀ c, Test K ((B c).prod A)} {a : ℝ}
  [Profiles] (P : System K)

theorem to_price {κ : ℝ} (hk : 0 < κ)
    (h : ∀ L : ScaledModel v κ, (∑ c, (((S c).read L).cost + (U.read L).cost - Asymptotic.const L.U a)) +
      (∑ c, (((S c).read L).cost + (U.read L).cost - Asymptotic.const L.U a)) ≤
      ∑ c, (((F c).read L).cost + ((W c).read L).cost)) :
    (∑ c, ((P.W v κ).cost (S c) + (P.W v κ).cost U - a)) +
    (∑ c, ((P.W v κ).cost (S c) + (P.W v κ).cost U - a)) ≤
    ∑ c, ((P.W v κ).cost (F c) + (P.W v κ).cost (W c)) := by
  transfer_price P.W_transfer v hk
  intro L
  rw [← Asymptotic.const_le (u:=L.U)]
  simp only [map_sub,map_add,map_sum,L.const_testPrice]
  exact h L

theorem to_zero (hU : U.Pure) (hS : ∀ c, (S c).Pure)
    (hF : ∀ c, (F c).Pure) (hW : ∀ c, (W c).Pure)
    (h : ∀ κ : ℝ, 0 < κ → ∀ L : ScaledModel v κ,
      (∑ c, (((S c).read L).cost + (U.read L).cost - Asymptotic.const L.U a)) +
      (∑ c, (((S c).read L).cost + (U.read L).cost - Asymptotic.const L.U a)) ≤
      ∑ c, (((F c).read L).cost + ((W c).read L).cost)) :
    (∑ c, (P.C.cost (S c) + P.C.cost U - a)) + (∑ c, (P.C.cost (S c) + P.C.cost U - a)) ≤
    ∑ c, (P.C.cost (F c) + P.C.cost (W c)) := by
  let e := ∑ c, ((S c).fee / v.place.weight + U.fee / v.place.weight)
  have he (κ : ℝ) (hk : 0 < κ) :
      (∑ c, (P.C.cost (S c) + P.C.cost U - a)) + (∑ c, (P.C.cost (S c) + P.C.cost U - a)) ≤
      (∑ c, (P.C.cost (F c) + P.C.cost (W c))) + κ * (e+e) := by
    have hl : (∑ c, (P.C.cost (S c) + P.C.cost U - a)) ≤
        (∑ c, ((P.W v κ).cost (S c) + (P.W v κ).cost U - a)) + κ * e := by
      unfold e
      rw [Finset.mul_sum,←sum_add_distrib]
      refine sum_le_sum fun c _ => ?_
      linarith only [P.pf_single v hk (hS c),P.pf_single v hk hU]
    have hr : (∑ c, ((P.W v κ).cost (F c) + (P.W v κ).cost (W c))) ≤ ∑ c, (P.C.cost (F c) + P.C.cost (W c)) :=
      sum_le_sum fun c _ => add_le_add (P.dom v hk (hF c)) (P.dom v hk (hW c))
    linarith only [hl,hr,to_price P hk (h κ hk)]
  have H : Continuous (fun κ : ℝ => (∑ c, (P.C.cost (F c) + P.C.cost (W c))) + κ * (e+e)) :=
    by fun_prop
  open scoped Topology in
    simpa only [zero_mul,add_zero] using
      ge_of_tendsto (H.continuousWithinAt (x:=0) (s:=Set.Ioi (0:ℝ)))
        (show ∀ᶠ κ in 𝓝[>] (0:ℝ), (∑ c, (P.C.cost (S c) + P.C.cost U - a)) +
          (∑ c, (P.C.cost (S c) + P.C.cost U - a)) ≤ (∑ c, (P.C.cost (F c) + P.C.cost (W c))) + κ * (e+e) from
          eventually_mem_nhdsWithin.mono fun κ hk => he κ hk)

#print axioms to_zero

end ErdosWoods.Comparison.Orders.Tree.Polar
