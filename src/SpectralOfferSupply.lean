import SpectralOfferEarned

/-!
# Every matched offer is supplied during the auxiliary sweep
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
  {A C : Type} [Fintype A]
  {S : R → ℝ} {q : A → R → ℕ} {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {h : R → ℝ} {H ε θ t : ℝ} {G j : ℕ}
  {Y : Auxiliary.Pool R G}
  (D : ∀ c : Fin (G^2), Opposite M S q f B h H ε G (fun r => (Y.Q (c,r)).val))
  (place : (Fin (G^2) × A) ↪ (C × Gal(K/ℚ)))
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hH : 0 ≤ H) (hθ : 0 ≤ θ)

open Sweep
variable (Z : Bands v.resPrime C) (T : Frame L.series P b)
  {U : Type} [Fintype U] [Nonempty U] {E : Env U} {x : R → U → 𝓞 K}
  {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {y : R → X → 𝓞 K}
  {V : Reading L.series A₀} {F W : Reading L.series (E.prod A₀)}
  {c : Fin (G^2)}

theorem bonus_supply (ht : 0 ≤ t) (hy : ∀ i, A₀.Typed I (y i))
    (hp : (G:ℝ)^6 < Real.log v.resPrime.val)
    (hb : ∀ c, bonuses D place hh Z T I j t y A₀ c θ ≤ V)
    (i : R) (he : ∀ l, i < l → y l ∈ visible (𝓞 K) V (t+H/2 + θ*(H/2))) :
    Z.Supply T I (Y.reduce K) (offer D place hh hr hH hθ j (t+H/2) i) V (y i) := by
  simp only [bonuses,sup_le_iff,Finset.sup_le_iff,mem_univ,forall_const] at hb
  constructor
  · intro a l n hn
    change 0 < jetDepth D place θ i a l (n.val+1) at hn
    have hu : (a,l) ∈ Set.range place := by
      by_contra hn'
      rw [unused D place hn'] at hn
      exact lt_irrefl _ hn
    obtain ⟨⟨c,x⟩,heq⟩ := hu
    have h₁ := expose_jet T _ ((D c).jet x (n.val+1)) ht hr hθ hy hp
      ((hb c).1 x n i) he
    have h₂ := depth_at (θ:=θ) D place c x i (n.val+1)
    rw [heq] at h₁ h₂
    change y i ∈ jetVisible T I (Z.shift a,emb v l) (n.val+1) (Z.band a) V
      (t+H/2 + jetDepth D place θ i a l (n.val+1))
    rw [h₂]
    exact h₁
  · rintro ⟨⟨c,k⟩,u⟩ _
    exact expose_residue ((D c).reductions Y c hh k u) hr hθ ((hb c).2 k u i) he

#print axioms bonus_supply

end ErdosWoods.Comparison.Orders.Tree.Polar
