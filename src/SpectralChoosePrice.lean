import SpectralReversePrice
import SpectralOfferHistory

/-!
# Convert the common sweep to an average lower bound for the selected face
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

namespace SelectedCost
open ErdosWoods.Comparison.Orders.Metric Tree.Polar

variable {R : Type} [Fintype R] [LinearOrder R]
    {G : ℕ} {x a z : R → α} {h S : R → ℝ} {v τ ε : ℝ}
    {W : Matrix R R (𝓞 K)}
    {L : Type} [Fintype L] {q : L → R → ℕ}
    {f : L → R ≃ R} {D : L → Matrix R R (𝓞 K)}
    {Q : R → ℕ}

variable (C : Fin (G^2) → SelectedCost M A P symbol penalty H (4*(G:ℝ)^5) v τ)
    (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ G)
    (hg : 1 ≤ (G:ℝ)) (hi : Fintype.card (R ⊕ R) ≤ (G:ℝ))
    (hH : 0 ≤ H) (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)

open OAI.NumberTheory.Transcendence.Arith
variable {Y : Auxiliary.Pool R G} (e : ∀ c : Fin (G^2),
    Opposite W S q f D h H ε G (fun i => (Y.Q (c,i)).val))
  (w : L → ℝ) (j : ℕ) (σ : ℝ)

def Compared (x a : R → α) :=
  Balanced (Fintype.card R) v (rate G * (H/2)) σ
    (fun c => (C c).value x W h)
    (fun c => (C c).value x 1 (fun _ => H/2))
    (fun c => (C c).value a 1 (fun _ => H/2 + rate G * (H/2)))
    (fun c => (C c).value a 1 (fun _ => H))
    (fun c => (C c).value (Sum.elim a x) (Paired.extend ((e c).T*W)) (Paired.depth h H))
    (fun c => (e c).jetTotal w j + (e c).resTotal Y c hh)

variable (ha : Function.Injective (Sum.elim a x))
    (hc : column M A (symbol ∘ Sum.elim a x) (penalty ∘ Sum.elim a x) =
      fun i => log (Paired.scales S i))
    (hb : ∀ i l j, multiplicity A (symbol ∘ a) i l j = 0)
    (h₀ : ∀ i, penalty (a i) = 0) (h₁ : ∀ i, penalty (x i) = 0)
include hs hS hg hi hH hh hr ha hc hb h₀ h₁

theorem Compared.average [Nonempty (Fin (G^2))] (hcomp : Compared C hh e w j σ x a)
    {u err : ℝ} (hcost : ∀ c,
      u + backward (Opposite.logs W S) h H v (Opposite.primeCost Y c K) (finrank ℚ K * ε) ≤
        commonShift R H v + 2*((e c).jetTotal w j + (e c).resTotal Y c hh) + err) :
    u - costError (rate G * (H/2)) σ τ err ≤ 𝔼 c, (C c).value x W h := by
  have ha' : Function.Injective a :=
    fun i k he => Sum.inl.inj (ha (show Sum.elim a x (.inl i) = Sum.elim a x (.inl k) from he))
  have hx : Function.Injective x :=
    fun i k he => Sum.inr.inj (ha (show Sum.elim a x (.inr i) = Sum.elim a x (.inr k) from he))
  refine Balanced.average (H:=H) hcomp ?_ ?_ ?_ ?_
  · intro c
    linarith only [(abs_le.mp ((C c).shift x hx h₁ (H/2) (by positivity) (by linarith))).1]
  · intro c
    have hu : H/2 + rate G * (H/2) ≤ H := by
      linarith only [mul_le_mul_of_nonneg_right (rate_le G) (show 0 ≤ H/2 from by positivity)]
    linarith only [(abs_le.mp ((C c).shift a ha' h₀ _ (by have := rate_nonneg G; positivity) hu)).1]
  · intro c
    linarith only [(abs_le.mp ((C c).shift a ha' h₀ H hH le_rfl)).2]
  intro c
  have hl := (C c).reverse_le hs hS hg hi hH hh hr (e c) ha hc hb
  exact le_trans (add_le_add le_rfl hl)
    (by rw [←add_assoc]; exact add_le_add (hcost c) le_rfl)

theorem Compared.choose [Nonempty (Fin (G^2))] (hcomp : Compared C hh e w j σ x a)
    {u err : ℝ} (hcost : ∀ c,
      u + backward (Opposite.logs W S) h H v (Opposite.primeCost Y c K) (finrank ℚ K * ε) ≤
        commonShift R H v + 2*((e c).jetTotal w j + (e c).resTotal Y c hh) + err) :
    ∃ c, u - costError (rate G * (H/2)) σ τ err ≤ (C c).value x W h := by
  have he := Compared.average C hs hS hg hi hH hh hr e w j σ ha hc hb h₀ h₁ hcomp hcost
  obtain ⟨c,_,hc⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨c,hc⟩

#print axioms Compared.average
#print axioms Compared.choose

end SelectedCost
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
