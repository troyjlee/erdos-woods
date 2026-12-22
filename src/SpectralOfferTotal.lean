import SpectralQuoteOffer

/-!
# The sweep discount agrees with the sum of the matched gains
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset Width
open scoped Classical
open ErdosWoods.Comparison.Orders.Metric
open Sweep.Bands
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {I : Sector} {R : Type} [Fintype R] [LinearOrder R] {M : Matrix R R (𝓞 K)}
  {A C : Type} [Fintype A] [Fintype C]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

open Sweep
variable (Z : Bands v.resPrime C) (w : A → ℝ)

theorem total_jets
    (hle : ∀ c x, (Z.band (place (c,x)).1).len = w x) :
    (∑ i, ∑ a, ∑ l, ∑ n : Fin j, (Z.band a).len * jetDepth D place θ i a l (n.val+1)) =
    θ * ∑ c, (D c).jetTotal w j := by
  let g (i : R) (u : C × Gal(K/ℚ)) :=
    ∑ n : Fin j, (Z.band u.1).len * jetDepth D place θ i u.1 u.2 (n.val+1)
  have he (i : R) : (∑ a, ∑ l, ∑ n : Fin j, (Z.band a).len *
      jetDepth D place θ i a l (n.val+1)) =
      ∑ c, ∑ x, ∑ n : Fin j, θ * (w x * (D c).jetGain x (n.val+1) i) := by
    rw [← Fintype.sum_prod_type (g i)]
    let p (z : Fin (G^2) × A) := ∑ n : Fin j, θ * (w z.2 * (D z.1).jetGain z.2 (n.val+1) i)
    rw [← Fintype.sum_prod_type p]
    symm
    refine Fintype.sum_of_injective place place.injective p (g i) ?_ ?_
    · rintro ⟨a,l⟩ hu
      simp [g,unused D place hu]
    · rintro ⟨c,x⟩
      apply sum_congr rfl
      intro n _
      dsimp
      rw [depth_at,hle]
      ring
  simp only [he]
  rw [sum_comm]
  simp only [Finset.mul_sum, Opposite.jetTotal]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,Fin.sum_univ_eq_sum_range (fun n => ∑ i, θ * (w x * (D c).jetGain x (n+1) i))]

omit [Fintype A] in
theorem total_residues :
    (∑ i, residueCredit (Y.field K) (resDepth D hh θ i)) =
      θ * ∑ c, (D c).resTotal Y c hh := by
  unfold residueCredit
  rw [sum_comm,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [resDepth,Nat.card_eq_fintype_card,Opposite.resTotal,Finset.mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  unfold Auxiliary.Pool.field
  ring

theorem total_offer (hle : ∀ c x, (Z.band (place (c,x)).1).len = w x) :
    (∑ i, Z.discount (Y.field K) (offer D place hh hr hH hθ j t i)) =
    θ * ∑ c, ((D c).jetTotal w j + (D c).resTotal Y c hh) := by
  simp only [discount,offer,sum_add_distrib,mul_add]
  rw [total_jets D place Z w hle,total_residues]

#print axioms total_offer

end ErdosWoods.Comparison.Orders.Tree.Polar
